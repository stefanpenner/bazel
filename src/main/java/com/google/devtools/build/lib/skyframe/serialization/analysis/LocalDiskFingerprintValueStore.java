// Copyright 2026 The Bazel Authors. All rights reserved.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//    http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
package com.google.devtools.build.lib.skyframe.serialization.analysis;

import static com.google.common.util.concurrent.Futures.immediateFailedFuture;
import static com.google.common.util.concurrent.Futures.immediateFuture;
import static com.google.devtools.build.lib.skyframe.serialization.WriteStatuses.immediateFailedWriteStatus;
import static com.google.devtools.build.lib.skyframe.serialization.WriteStatuses.immediateWriteStatus;
import static java.nio.charset.StandardCharsets.UTF_8;

import com.github.luben.zstd.Zstd;
import com.github.luben.zstd.ZstdException;
import com.google.common.collect.ImmutableList;
import com.google.common.hash.Hashing;
import com.google.common.util.concurrent.ListenableFuture;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.KeyBytesProvider;
import com.google.devtools.build.lib.skyframe.serialization.WriteStatus;
import java.io.Closeable;
import java.io.IOException;
import java.lang.foreign.Arena;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.ValueLayout;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.file.DirectoryIteratorException;
import java.nio.file.DirectoryStream;
import java.nio.file.FileAlreadyExistsException;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.NoSuchFileException;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.nio.file.attribute.BasicFileAttributes;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.locks.ReentrantLock;
import java.util.zip.CRC32;
import javax.annotation.Nullable;

/**
 * Format-v5 ({@code SKY5}) memory-mapped, zstd block-compressed, sorted segment-pack persistent
 * {@link FingerprintValueStore} with strictly read-only 2-layer support and O(K)-memory streaming
 * single-pack compaction.
 *
 * <p>On-disk layout under {@code <cacheDir>/v5/}:
 *
 * <ul>
 *   <li>{@code v5/store.id} — immutable UUID identifying the store generation.
 *   <li>{@code v5/gc.lock} — cross-process OS flock serializing {@code [flush -> manifest]} and
 *       compaction/pruning windows (formally verified in {@code LocalAnalysisCacheV5.tla}).
 *   <li>{@code v5/chunks/seg-<uuid>.pack} — shared content-addressed chunks and root entries.
 *   <li>{@code v5/inv/<snapshotDigest>/seg-<uuid>.pack} — snapshot-namespaced invalidation DAGs.
 *   <li>{@code v5/metadata/} — checksummed immutable baseline manifests.
 *   <li>{@code v5/tmp/} — same-filesystem staging area for atomic segment publication.
 * </ul>
 *
 * <p>Each {@code SKY5} packfile consists of:
 *
 * <ol>
 *   <li>Sequential payload blocks (64 KiB target size), adaptively zstd-compressed (level 3) when
 *       compression saves >=10%, otherwise stored raw.
 *   <li>A 24-byte-per-block Block Table ({@code fileOffset(8) | storedLen(4) | rawLen(4) |
 *       rawCrc32(4) | flags(4)}).
 *   <li>A 257-entry (1,028-byte) top-byte Prefix Directory narrowing binary search to 1/256th.
 *   <li>A sorted 32-byte-per-entry flat index ({@code keyHi(8) | keyLo(8) | blockIdx(4) |
 *       offsetInBlock(4) | valLenAndDomain(4) | valCrc32(4)}). Bit 31 of {@code valLenAndDomain}
 *       discriminates native 16-byte keys ({@code 0}) from SHA-256-normalized variable-length keys
 *       ({@code 1}), preventing cross-domain aliasing with zero extra index bytes. Zero-length
 *       values use explicit {@code blockIdx = -1}.
 *   <li>A 32-byte checksummed {@code SKY5} footer.
 * </ol>
 */
public final class LocalDiskFingerprintValueStore implements FingerprintValueStore, Closeable {

  static final String FORMAT_VERSION_DIR = "v5";
  static final String STORE_ID_FILENAME = "store.id";
  static final String GC_LOCK_FILENAME = "gc.lock";

  static final int SEGMENT_MAGIC = 0x534B5935; // "SKY5"
  static final int FOOTER_BYTES = 32;
  static final int BLOCK_ENTRY_BYTES = 24;
  static final int PREFIX_DIR_ENTRIES = 257;
  static final int PREFIX_DIR_BYTES = PREFIX_DIR_ENTRIES * 4;
  static final int INDEX_ENTRY_BYTES = 32;

  static final int EMPTY_VALUE_BLOCK_IDX = -1;
  static final int KEY_HASHED_FLAG = 0x8000_0000;
  static final int VAL_LEN_MASK = 0x7FFF_FFFF;

  static final int BLOCK_FLAG_RAW = 0;
  static final int BLOCK_FLAG_ZSTD = 1;

  private static final byte[] EMPTY_BYTES = new byte[0];
  private static final int BLOCK_TARGET_BYTES = 64 * 1024; // 64 KiB raw payload block
  private static final int ZSTD_COMPRESSION_LEVEL = 3;
  // Bounded decompressed block LRU cache: up to 128 blocks <= 256 KiB each (max ~32 MiB/store).
  private static final int BLOCK_CACHE_MAX_ENTRIES = 128;
  private static final int BLOCK_CACHE_MAX_BLOCK_BYTES = 256 * 1024;
  private static final int MAX_BLOCK_RAW_BYTES = 256 * 1024 * 1024; // 256 MiB per value/block
  private static final int MAX_BLOCK_COUNT = 2_000_000;
  private static final int MAX_INDEX_ENTRIES = 4_000_000; // 128 MiB max index per segment
  private static final int MAX_ZERO_PROGRESS_ATTEMPTS = 8;

  private static final ValueLayout.OfLong JAVA_LONG_BE =
      ValueLayout.JAVA_LONG_UNALIGNED.withOrder(ByteOrder.BIG_ENDIAN);
  private static final ValueLayout.OfInt JAVA_INT_BE =
      ValueLayout.JAVA_INT_UNALIGNED.withOrder(ByteOrder.BIG_ENDIAN);

  private static final AtomicLong NEXT_SEGMENT_ID = new AtomicLong(1);
  // In-process locks keyed by canonical storeRoot path so multiple threads in the same JVM
  // serialize cleanly before acquiring the OS FileLock (which is per-process on POSIX).
  private static final ConcurrentHashMap<Path, ReentrantLock> PROCESS_LOCKS =
      new ConcurrentHashMap<>();

  /**
   * Snapshot of a store directory's canonical path, filesystem identity (inode/device key), and
   * immutable {@code v5/store.id} token. Detects both symlink switches and in-place directory
   * replacements at the same pathname across commands on a persistent Bazel server.
   */
  record DirIdentity(
      Path canonicalPath,
      @Nullable Object dirFileKey,
      @Nullable Object v5FileKey,
      String storeId) {}

  /** Summary returned by {@link #compact(LocalSkycacheMetadataStore, int)}. */
  record CompactionStats(
      int chunkSegmentsBefore,
      int chunkSegmentsAfter,
      int invNamespacesCompacted,
      int manifestsPruned,
      int invDirsPruned) {
    static CompactionStats noop(int chunkSegments) {
      return new CompactionStats(chunkSegments, chunkSegments, 0, 0, 0);
    }
  }

  private static final boolean IS_WINDOWS =
      System.getProperty("os.name", "").toLowerCase(Locale.ROOT).contains("win");

  /** Package-private hook for deterministic directory-sync failure testing. */
  @FunctionalInterface
  interface DirectorySyncer {
    void sync(Path dir) throws IOException;
  }

  /** Package-private hook for deterministic directory attribute I/O failure testing. */
  @FunctionalInterface
  interface DirectoryAttributeReader {
    BasicFileAttributes read(Path dir) throws IOException;
  }

  private static volatile DirectorySyncer directorySyncer =
      LocalDiskFingerprintValueStore::defaultSyncDirectory;
  private static volatile DirectoryAttributeReader directoryAttributeReader =
      dir -> Files.readAttributes(dir, BasicFileAttributes.class, LinkOption.NOFOLLOW_LINKS);

  static void setDirectorySyncerForTesting(@Nullable DirectorySyncer syncer) {
    directorySyncer =
        syncer != null ? syncer : LocalDiskFingerprintValueStore::defaultSyncDirectory;
  }

  static void setDirectoryAttributeReaderForTesting(@Nullable DirectoryAttributeReader reader) {
    directoryAttributeReader =
        reader != null
            ? reader
            : dir ->
                Files.readAttributes(dir, BasicFileAttributes.class, LinkOption.NOFOLLOW_LINKS);
  }

  private static final class PackLimitExceededException extends IOException {
    PackLimitExceededException(String message) {
      super(message);
    }
  }

  /**
   * Exclusive cross-process + in-process lock over {@code v5/gc.lock} protecting publication
   * ({@code [flush -> manifest]}) and compaction/pruning windows. Supports reentrant nesting on the
   * same thread so publication can invoke compaction while holding the outer lock.
   */
  static final class StoreLock implements Closeable {
    private final ReentrantLock jvmLock;
    @Nullable private final FileChannel lockChannel;
    @Nullable private final FileLock osLock;
    private boolean released = false;

    private StoreLock(
        ReentrantLock jvmLock, @Nullable FileChannel lockChannel, @Nullable FileLock osLock) {
      this.jvmLock = jvmLock;
      this.lockChannel = lockChannel;
      this.osLock = osLock;
    }

    @Override
    public void close() {
      if (released) {
        return;
      }
      released = true;
      try {
        if (osLock != null) {
          try {
            osLock.release();
          } catch (IOException ignored) {
          }
        }
        if (lockChannel != null) {
          try {
            lockChannel.close();
          } catch (IOException ignored) {
          }
        }
      } finally {
        jvmLock.unlock();
      }
    }
  }

  private final Path canonicalCacheDir;
  private final Path storeRoot;
  private final Path chunksDir;
  private final String storeId;
  @Nullable private final Path tmpDir;
  @Nullable private final Path gcLockFile;
  private final boolean readOnly;
  @Nullable private final LocalDiskFingerprintValueStore baseStore;
  private final BlockCache blockCache;
  private final SegmentNamespace chunksNamespace;
  private final Path invBaseDir;
  private final Object lifecycleLock = new Object();
  private final Map<String, SegmentNamespace> invNamespaces = new HashMap<>();
  private volatile boolean closed = false;

  private final AtomicLong valueBytesReceived = new AtomicLong();
  private final AtomicLong valueBytesSent = new AtomicLong();
  private final AtomicLong keyBytesSent = new AtomicLong();
  private final AtomicLong entriesWritten = new AtomicLong();
  private final AtomicLong entriesFound = new AtomicLong();
  private final AtomicLong entriesNotFound = new AtomicLong();
  private final AtomicLong getBatches = new AtomicLong();
  private final AtomicLong setBatches = new AtomicLong();

  public LocalDiskFingerprintValueStore(Path cacheDir) throws IOException {
    this(cacheDir, /* readOnly= */ false, /* baseStore= */ null);
  }

  /**
   * Opens a strictly read-only store over {@code baseDir}. Never creates directories or writes any
   * files under {@code baseDir} (safe for read-only filesystem mounts such as Firecracker block
   * devices or {@code chmod a-w} shared merged layers).
   */
  public static LocalDiskFingerprintValueStore openReadOnly(Path baseDir) throws IOException {
    return new LocalDiskFingerprintValueStore(baseDir, /* readOnly= */ true, /* baseStore= */ null);
  }

  /**
   * Opens a single-layer or two-layer store combining an optional strictly read-only {@code
   * baseDir} beneath an optional writable {@code localDir}.
   */
  public static LocalDiskFingerprintValueStore openLayered(
      @Nullable Path baseDir, @Nullable Path localDir) throws IOException {
    if (baseDir == null && localDir == null) {
      throw new IllegalArgumentException("At least one of baseDir or localDir must be set");
    }
    if (localDir == null) {
      return openReadOnly(baseDir);
    }
    if (baseDir == null) {
      return new LocalDiskFingerprintValueStore(localDir);
    }
    Path realBase = resolveDeepestRealPath(baseDir);
    Path realLocal = resolveDeepestRealPath(localDir);
    validateDisjointTrees(realBase, realLocal);
    LocalDiskFingerprintValueStore base = openReadOnly(realBase);
    try {
      return new LocalDiskFingerprintValueStore(realLocal, /* readOnly= */ false, base);
    } catch (IOException | RuntimeException e) {
      base.close();
      throw e;
    }
  }

  private LocalDiskFingerprintValueStore(
      Path cacheDir, boolean readOnly, @Nullable LocalDiskFingerprintValueStore baseStore)
      throws IOException {
    this.canonicalCacheDir = resolveDeepestRealPath(cacheDir);
    if (readOnly && Files.exists(canonicalCacheDir) && !Files.isDirectory(canonicalCacheDir)) {
      throw new IOException(
          "Read-only local analysis cache path is not a directory: " + canonicalCacheDir);
    }
    this.readOnly = readOnly;
    this.baseStore = baseStore;
    this.blockCache = new BlockCache(BLOCK_CACHE_MAX_ENTRIES);
    this.storeRoot = canonicalCacheDir.resolve(FORMAT_VERSION_DIR);
    this.chunksDir = storeRoot.resolve("chunks");
    this.invBaseDir = storeRoot.resolve("inv");
    if (readOnly) {
      this.tmpDir = null;
      this.gcLockFile = null;
      this.storeId = readStoreIdOrEmpty(storeRoot);
      this.chunksNamespace =
          new SegmentNamespace(
              chunksDir,
              /* tmpDir= */ null,
              /* readOnly= */ true,
              /* pruneable= */ false,
              null,
              null,
              blockCache);
    } else {
      Path baseReal = baseStore != null ? baseStore.canonicalCacheDir : null;
      if (baseReal != null) {
        validateDisjointTrees(baseReal, canonicalCacheDir);
      }
      this.tmpDir = storeRoot.resolve("tmp");
      this.gcLockFile = storeRoot.resolve(GC_LOCK_FILENAME);
      ensureWritableContainedDirectory(canonicalCacheDir, canonicalCacheDir, baseReal);
      ensureWritableContainedDirectory(storeRoot, canonicalCacheDir, baseReal);
      ensureWritableContainedDirectory(chunksDir, canonicalCacheDir, baseReal);
      ensureWritableContainedDirectory(invBaseDir, canonicalCacheDir, baseReal);
      ensureWritableContainedDirectory(tmpDir, canonicalCacheDir, baseReal);
      this.storeId = ensureStoreId(storeRoot, tmpDir);
      this.chunksNamespace =
          new SegmentNamespace(
              chunksDir,
              tmpDir,
              /* readOnly= */ false,
              /* pruneable= */ false,
              canonicalCacheDir,
              baseReal,
              blockCache);
    }
    try {
      this.chunksNamespace.refresh();
    } catch (IOException | RuntimeException e) {
      this.chunksNamespace.close();
      throw e;
    }
  }

  /** Acquires the cross-process + in-process exclusive lock on {@code v5/gc.lock}. */
  StoreLock acquireExclusiveStoreLock() throws IOException {
    ensureOpen();
    if (readOnly || gcLockFile == null) {
      throw new IOException("Cannot acquire store write lock on read-only cache");
    }
    validateWritableDirectories();
    if (Files.isSymbolicLink(gcLockFile)) {
      throw new IOException("Local analysis cache gc.lock must not be a symlink: " + gcLockFile);
    }
    ReentrantLock jvmLock =
        PROCESS_LOCKS.computeIfAbsent(storeRoot, unused -> new ReentrantLock());
    boolean alreadyHeldByCurrentThread = jvmLock.isHeldByCurrentThread();
    jvmLock.lock();
    if (alreadyHeldByCurrentThread) {
      // Nested reentrant acquisition on the same thread: outer StoreLock owns the OS FileLock.
      return new StoreLock(jvmLock, null, null);
    }
    FileChannel ch = null;
    FileLock osLock = null;
    try {
      ch =
          FileChannel.open(
              gcLockFile,
              StandardOpenOption.CREATE,
              StandardOpenOption.READ,
              StandardOpenOption.WRITE);
      osLock = ch.lock();
      return new StoreLock(jvmLock, ch, osLock);
    } catch (IOException | RuntimeException e) {
      if (osLock != null) {
        try {
          osLock.release();
        } catch (IOException ignored) {
        }
      }
      if (ch != null) {
        try {
          ch.close();
        } catch (IOException ignored) {
        }
      }
      jvmLock.unlock();
      throw e;
    }
  }

  static Path resolveDeepestRealPath(Path rawPath) throws IOException {
    Path normalized = rawPath.toAbsolutePath().normalize();
    Path cursor = normalized;
    List<Path> tail = new ArrayList<>();
    while (cursor != null && !Files.exists(cursor)) {
      Path name = cursor.getFileName();
      if (name != null) {
        tail.add(name);
      }
      cursor = cursor.getParent();
    }
    if (cursor == null) {
      return normalized;
    }
    Path resolved = cursor.toRealPath();
    for (int i = tail.size() - 1; i >= 0; i--) {
      resolved = resolved.resolve(tail.get(i));
    }
    return resolved.normalize();
  }

  static void validateDisjointTrees(Path realBase, Path realLocal) throws IOException {
    if (realLocal.startsWith(realBase) || realBase.startsWith(realLocal)) {
      throw new IOException(
          "Local analysis cache base_dir ("
              + realBase
              + ") and local_dir ("
              + realLocal
              + ") must be disjoint non-overlapping directories");
    }
    if (Files.exists(realBase)
        && Files.exists(realLocal)
        && Files.isSameFile(realBase, realLocal)) {
      throw new IOException(
          "Local analysis cache base_dir and local_dir resolve to the same directory: " + realLocal);
    }
  }

  static void validateWritablePathNoCreate(
      Path target, Path expectedRoot, @Nullable Path forbiddenBase) throws IOException {
    if (Files.isSymbolicLink(target)) {
      throw new IOException(
          "Writable local analysis cache directory must not be a symbolic link: " + target);
    }
    if (!target.equals(expectedRoot)) {
      Path rel = expectedRoot.relativize(target);
      Path cur = expectedRoot;
      for (Path part : rel) {
        cur = cur.resolve(part);
        if (Files.isSymbolicLink(cur)) {
          throw new IOException(
              "Writable local analysis cache component must not be a symbolic link: " + cur);
        }
      }
    }
    Path preResolved = resolveDeepestRealPath(target);
    Path expectedReal = resolveDeepestRealPath(expectedRoot);
    if (!preResolved.startsWith(expectedReal)) {
      throw new IOException(
          "Writable local analysis cache path escaped root ("
              + preResolved
              + " outside "
              + expectedReal
              + ")");
    }
    if (forbiddenBase != null) {
      validateDisjointTrees(resolveDeepestRealPath(forbiddenBase), preResolved);
    }
    if (Files.exists(target) && !Files.isDirectory(target)) {
      throw new IOException("Local analysis cache path is not a directory: " + target);
    }
  }

  static void ensureWritableContainedDirectory(
      Path target, Path expectedRoot, @Nullable Path forbiddenBase) throws IOException {
    validateWritablePathNoCreate(target, expectedRoot, forbiddenBase);
    if (!Files.exists(expectedRoot, LinkOption.NOFOLLOW_LINKS)) {
      Files.createDirectories(expectedRoot);
      Path parent = expectedRoot.getParent();
      if (parent != null && Files.isDirectory(parent)) {
        syncDirectoryRequired(parent);
      }
    }
    if (!target.equals(expectedRoot)) {
      Path rel = expectedRoot.relativize(target);
      Path cur = expectedRoot;
      for (Path part : rel) {
        cur = cur.resolve(part);
        if (!Files.exists(cur, LinkOption.NOFOLLOW_LINKS)) {
          try {
            Files.createDirectory(cur);
            Path parent = cur.getParent();
            if (parent != null) {
              syncDirectoryRequired(parent);
            }
          } catch (FileAlreadyExistsException raced) {
            if (!Files.isDirectory(cur, LinkOption.NOFOLLOW_LINKS)) {
              throw raced;
            }
          }
        }
      }
    }
    Path actualReal = target.toRealPath();
    Path expectedReal = expectedRoot.toRealPath();
    if (!actualReal.startsWith(expectedReal)) {
      throw new IOException(
          "Writable local analysis cache directory escaped root ("
              + actualReal
              + " outside "
              + expectedReal
              + ")");
    }
    if (forbiddenBase != null) {
      Path realForbidden = resolveDeepestRealPath(forbiddenBase);
      validateDisjointTrees(realForbidden, actualReal);
    }
  }

  /**
   * Required durability barrier for directory entries (atomic renames, newly created directories,
   * and manifest unlinks prior to destructive invalidation pruning). Propagates genuine I/O errors
   * on POSIX; falls back only when directory sync is explicitly unsupported by the platform.
   */
  static void syncDirectoryRequired(Path dir) throws IOException {
    directorySyncer.sync(dir);
  }

  /** Best-effort directory sync used only after already-safe post-cleanup unlinks. */
  static void syncDirectoryBestEffort(Path dir) {
    try {
      directorySyncer.sync(dir);
    } catch (IOException ignored) {
    }
  }

  private static void defaultSyncDirectory(Path dir) throws IOException {
    try (FileChannel ch = FileChannel.open(dir, StandardOpenOption.READ)) {
      ch.force(/* metaData= */ true);
    } catch (UnsupportedOperationException ignored) {
      // Filesystem provider explicitly does not support FileChannel sync on directories.
    } catch (IOException e) {
      if (IS_WINDOWS) {
        // Windows does not support FileChannel.open on directory handles.
        return;
      }
      throw e;
    }
  }

  static DirIdentity inspectDirIdentity(Path rawDir) throws IOException {
    Path canonical = resolveDeepestRealPath(rawDir);
    Object dirKey = readFileKeyOrNull(canonical);
    Path v5 = canonical.resolve(FORMAT_VERSION_DIR);
    Object v5Key = readFileKeyOrNull(v5);
    String id = readStoreIdOrEmpty(v5);
    return new DirIdentity(canonical, dirKey, v5Key, id);
  }

  @Nullable
  private static Object readFileKeyOrNull(Path p) {
    if (!Files.exists(p)) {
      return null;
    }
    try {
      return Files.readAttributes(p, BasicFileAttributes.class).fileKey();
    } catch (IOException ignored) {
      return null;
    }
  }

  static String readStoreIdOrEmpty(Path v5Root) {
    Path idFile = v5Root.resolve(STORE_ID_FILENAME);
    if (!Files.isRegularFile(idFile)) {
      return "";
    }
    try {
      return Files.readString(idFile, UTF_8).trim();
    } catch (IOException ignored) {
      return "";
    }
  }

  private static String ensureStoreId(Path v5Root, Path tmpDir) throws IOException {
    Path idFile = v5Root.resolve(STORE_ID_FILENAME);
    if (Files.isSymbolicLink(idFile)) {
      throw new IOException("Local analysis cache store.id must not be a symbolic link: " + idFile);
    }
    if (Files.isRegularFile(idFile)) {
      String existing = Files.readString(idFile, UTF_8).trim();
      if (!existing.isEmpty()) {
        return existing;
      }
    }
    String generated = UUID.randomUUID().toString();
    Path tmp = tmpDir.resolve("store-id." + UUID.randomUUID() + ".tmp");
    try {
      byte[] bytes = (generated + "\n").getBytes(UTF_8);
      try (FileChannel ch =
          FileChannel.open(tmp, StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
        ByteBuffer buf = ByteBuffer.wrap(bytes);
        while (buf.hasRemaining()) {
          ch.write(buf);
        }
        ch.force(/* metaData= */ true);
      }
      try {
        Files.createLink(idFile, tmp);
        syncDirectoryRequired(v5Root);
        return generated;
      } catch (FileAlreadyExistsException raced) {
        String existing = Files.readString(idFile, UTF_8).trim();
        if (!existing.isEmpty()) {
          return existing;
        }
        throw new IOException("Corrupt empty store.id at " + idFile);
      }
    } finally {
      try {
        Files.deleteIfExists(tmp);
      } catch (IOException ignored) {
      }
    }
  }

  boolean isReadOnly() {
    return readOnly;
  }

  boolean hasBaseStore() {
    return baseStore != null;
  }

  Path getCanonicalCacheDir() {
    return canonicalCacheDir;
  }

  Path getV2Root() {
    return storeRoot;
  }

  String getStoreId() {
    return storeId;
  }

  String getBaseStoreId() {
    return baseStore != null ? baseStore.storeId : "";
  }

  boolean deduplicatesAgainstBase() {
    return baseStore != null && !baseStore.storeId.isEmpty();
  }

  ImmutableList<String> getLoadedChunkSegmentNames() {
    return chunksNamespace.getLoadedSegmentNamesSorted();
  }

  ImmutableList<String> getBaseLoadedChunkSegmentNames() {
    return baseStore != null ? baseStore.getLoadedChunkSegmentNames() : ImmutableList.of();
  }

  void validateWritableDirectories() throws IOException {
    if (readOnly) {
      return;
    }
    Path baseReal = baseStore != null ? baseStore.canonicalCacheDir : null;
    ensureWritableContainedDirectory(canonicalCacheDir, canonicalCacheDir, baseReal);
    ensureWritableContainedDirectory(storeRoot, canonicalCacheDir, baseReal);
    ensureWritableContainedDirectory(chunksDir, canonicalCacheDir, baseReal);
    ensureWritableContainedDirectory(invBaseDir, canonicalCacheDir, baseReal);
    if (tmpDir != null) {
      ensureWritableContainedDirectory(tmpDir, canonicalCacheDir, baseReal);
    }
  }

  void refreshChunks() throws IOException {
    ensureOpen();
    if (baseStore != null) {
      baseStore.refreshChunks();
    }
    chunksNamespace.refresh();
    evictDeletedInvalidationNamespaces();
  }

  /**
   * Evicts and closes cached invalidation namespaces whose directories were pruned on disk (e.g.,
   * by another process), preventing persistent servers from pinning unlinked mmap files.
   */
  void evictDeletedInvalidationNamespaces() {
    List<SegmentNamespace> toClose = new ArrayList<>();
    synchronized (lifecycleLock) {
      if (closed || invNamespaces.isEmpty()) {
        return;
      }
      List<String> vanished = new ArrayList<>();
      for (Map.Entry<String, SegmentNamespace> e : invNamespaces.entrySet()) {
        SegmentNamespace ns = e.getValue();
        if (!ns.hasActiveStaging()
            && !Files.exists(invBaseDir.resolve(e.getKey()), LinkOption.NOFOLLOW_LINKS)) {
          vanished.add(e.getKey());
        }
      }
      for (String snap : vanished) {
        SegmentNamespace removed = invNamespaces.remove(snap);
        if (removed != null) {
          toClose.add(removed);
        }
      }
    }
    for (SegmentNamespace ns : toClose) {
      ns.close();
    }
    if (baseStore != null) {
      baseStore.evictDeletedInvalidationNamespaces();
    }
  }

  void abortAllStaging() {
    if (readOnly) {
      return;
    }
    chunksNamespace.abortStaging();
    List<SegmentNamespace> snapshot;
    synchronized (lifecycleLock) {
      snapshot = new ArrayList<>(invNamespaces.values());
    }
    for (SegmentNamespace ns : snapshot) {
      ns.abortStaging();
    }
    evictDeletedInvalidationNamespaces();
  }

  void flushAllSegments() throws IOException {
    ensureOpen();
    if (readOnly) {
      throw new IOException("Cannot flush segments on a read-only local analysis cache store");
    }
    try (StoreLock ignored = acquireExclusiveStoreLock()) {
      SegmentNamespace baseChunks = baseStore != null ? baseStore.chunksNamespace : null;
      if (baseChunks != null) {
        baseChunks.refresh();
      }
      chunksNamespace.flushStagedSegment(baseChunks);
      List<Map.Entry<String, SegmentNamespace>> snapshot;
      synchronized (lifecycleLock) {
        snapshot = new ArrayList<>(invNamespaces.entrySet());
      }
      for (Map.Entry<String, SegmentNamespace> e : snapshot) {
        SegmentNamespace baseInv =
            baseStore != null ? baseStore.getOrOpenInvNamespace(e.getKey()) : null;
        if (baseInv != null) {
          baseInv.refresh();
        }
        e.getValue().flushStagedSegment(baseInv);
      }
    }
  }

  /**
   * Cross-process locked, crash-safe, O(K)-memory streaming single-pack compactor.
   *
   * <p>Holds {@code v5/gc.lock} for the entire compaction and pruning window so concurrent writers
   * publishing segments + manifests cannot race with pruning. Aborts manifest/invalidation pruning
   * completely if any manifest read or directory sync fails with an I/O error.
   */
  CompactionStats compact(
      @Nullable LocalSkycacheMetadataStore metaStore, int retainBaselinesPerConfig)
      throws IOException {
    ensureOpen();
    if (readOnly) {
      throw new IOException("Cannot compact a read-only local analysis cache store");
    }
    try (StoreLock ignored = acquireExclusiveStoreLock()) {
      validateWritableDirectories();
      if (metaStore != null) {
        metaStore.validateWritableDirectories();
      }
      cleanupAbandonedCompactionTempsLocked();
      evictDeletedInvalidationNamespaces();

      chunksNamespace.refresh();
      int chunkSegsBefore = chunksNamespace.loadedSegmentCount();
      int chunkSegsAfter = chunkSegsBefore;
      if (chunkSegsBefore >= 2) {
        chunksNamespace.compactToSingleSegment();
        chunkSegsAfter = chunksNamespace.loadedSegmentCount();
      }

      int manifestsPruned = 0;
      Set<String> retainedSnapshots = null;
      if (metaStore != null && retainBaselinesPerConfig > 0) {
        LocalSkycacheMetadataStore.PruneResult pruneRes =
            metaStore.pruneExcessManifests(retainBaselinesPerConfig);
        manifestsPruned = pruneRes.prunedCount();
        retainedSnapshots = pruneRes.retainedSnapshotDigests();
      }

      int invCompacted = 0;
      int invPruned = 0;
      if (Files.isDirectory(invBaseDir)) {
        List<Path> invDirs = new ArrayList<>();
        try (DirectoryStream<Path> stream = Files.newDirectoryStream(invBaseDir)) {
          for (Path p : stream) {
            if (Files.isDirectory(p) && !Files.isSymbolicLink(p)) {
              invDirs.add(p);
            }
          }
        } catch (DirectoryIteratorException e) {
          throw e.getCause();
        }
        for (Path scopeDir : invDirs) {
          String snap = scopeDir.getFileName().toString();
          if (retainedSnapshots != null && !retainedSnapshots.contains(snap)) {
            SegmentNamespace openNs;
            synchronized (lifecycleLock) {
              openNs = invNamespaces.get(snap);
              if (openNs != null && openNs.hasActiveStaging()) {
                // Never prune a namespace actively staged in-process.
                continue;
              }
              invNamespaces.remove(snap);
            }
            if (openNs != null) {
              openNs.close();
            }
            if (deleteManagedPackFilesOnly(scopeDir)) {
              invPruned++;
            }
            continue;
          }
          SegmentNamespace ns = getOrOpenInvNamespace(snap);
          ns.refresh();
          if (ns.loadedSegmentCount() >= 2 && !ns.hasActiveStaging()) {
            if (ns.compactToSingleSegment()) {
              invCompacted++;
            }
          }
        }
      }

      return new CompactionStats(
          chunkSegsBefore, chunkSegsAfter, invCompacted, manifestsPruned, invPruned);
    }
  }

  /**
   * Recovers abandoned {@code compact-*.tmp} spool files left by a previously crashed compactor.
   * Safe because compaction exclusively runs while holding {@code v5/gc.lock}.
   */
  private void cleanupAbandonedCompactionTempsLocked() {
    if (tmpDir == null || !Files.isDirectory(tmpDir, LinkOption.NOFOLLOW_LINKS)) {
      return;
    }
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(tmpDir, "compact-*.tmp")) {
      for (Path p : stream) {
        if (!Files.isSymbolicLink(p) && Files.isRegularFile(p, LinkOption.NOFOLLOW_LINKS)) {
          try {
            Files.deleteIfExists(p);
          } catch (IOException ignored) {
          }
        }
      }
    } catch (IOException | DirectoryIteratorException ignored) {
    }
  }

  /**
   * Deletes only managed {@code seg-*.pack} files inside {@code dir} and removes {@code dir} iff it
   * becomes empty. Never touches foreign files or symlinks.
   */
  private boolean deleteManagedPackFilesOnly(Path dir) throws IOException {
    validateWritablePathNoCreate(
        dir, canonicalCacheDir, baseStore != null ? baseStore.canonicalCacheDir : null);
    boolean foreignFilePresent = false;
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(dir)) {
      for (Path p : stream) {
        String name = p.getFileName().toString();
        if (!Files.isSymbolicLink(p)
            && Files.isRegularFile(p)
            && name.startsWith("seg-")
            && name.endsWith(".pack")) {
          Files.deleteIfExists(p);
        } else {
          foreignFilePresent = true;
        }
      }
    } catch (DirectoryIteratorException e) {
      throw e.getCause();
    }
    syncDirectoryBestEffort(dir);
    if (!foreignFilePresent) {
      try {
        boolean deleted = Files.deleteIfExists(dir);
        syncDirectoryBestEffort(invBaseDir);
        return deleted;
      } catch (IOException ignored) {
        return false;
      }
    }
    return false;
  }

  @Override
  public void close() {
    List<SegmentNamespace> toClose;
    synchronized (lifecycleLock) {
      if (closed) {
        return;
      }
      closed = true;
      toClose = new ArrayList<>(invNamespaces.values());
      invNamespaces.clear();
    }
    chunksNamespace.close();
    for (SegmentNamespace ns : toClose) {
      ns.close();
    }
    blockCache.clear();
    if (baseStore != null) {
      baseStore.close();
    }
  }

  public void resetStats() {
    valueBytesReceived.set(0);
    valueBytesSent.set(0);
    keyBytesSent.set(0);
    entriesWritten.set(0);
    entriesFound.set(0);
    entriesNotFound.set(0);
    getBatches.set(0);
    setBatches.set(0);
  }

  @Override
  public Stats getStats() {
    return new Stats(
        valueBytesReceived.get(),
        valueBytesSent.get(),
        keyBytesSent.get(),
        entriesWritten.get(),
        entriesFound.get(),
        entriesNotFound.get(),
        getBatches.get(),
        setBatches.get(),
        ImmutableList.of(),
        ImmutableList.of(),
        ImmutableList.of(),
        ImmutableList.of());
  }

  @Override
  public WriteStatus put(KeyBytesProvider fingerprint, byte[] serializedBytes) {
    return putIntoNamespace(
        chunksNamespace,
        baseStore != null ? baseStore.chunksNamespace : null,
        /* allowDedupFromBase= */ deduplicatesAgainstBase(),
        fingerprint.toBytes(),
        serializedBytes);
  }

  @Override
  public ListenableFuture<byte[]> get(KeyBytesProvider fingerprint) throws IOException {
    ensureOpen();
    byte[] bytes =
        readFromNamespace(
            chunksNamespace,
            baseStore != null ? baseStore.chunksNamespace : null,
            fingerprint.toBytes());
    if (bytes == null) {
      return immediateFailedFuture(new MissingFingerprintValueException(fingerprint));
    }
    return immediateFuture(bytes);
  }

  @Nullable
  public byte[] getRawBytesOrNull(byte[] rawKey) throws IOException {
    ensureOpen();
    return readFromNamespace(
        chunksNamespace, baseStore != null ? baseStore.chunksNamespace : null, rawKey);
  }

  public FingerprintValueStore scopedInvalidationStore(
      String snapshotDigest, boolean returnNullOnMissing) throws IOException {
    ensureOpen();
    SegmentNamespace ns = getOrOpenInvNamespace(snapshotDigest);
    ns.refresh();
    SegmentNamespace baseNs = null;
    if (baseStore != null) {
      baseNs = baseStore.getOrOpenInvNamespace(snapshotDigest);
      baseNs.refresh();
    }
    final SegmentNamespace finalBaseNs = baseNs;
    return new FingerprintValueStore() {
      @Override
      public WriteStatus put(KeyBytesProvider fingerprint, byte[] serializedBytes) {
        return putIntoNamespace(
            ns,
            finalBaseNs,
            /* allowDedupFromBase= */ false,
            fingerprint.toBytes(),
            serializedBytes);
      }

      @Override
      public ListenableFuture<byte[]> get(KeyBytesProvider fingerprint) throws IOException {
        ensureOpen();
        byte[] bytes = readFromNamespace(ns, finalBaseNs, fingerprint.toBytes());
        if (bytes == null) {
          return returnNullOnMissing
              ? immediateFuture(null)
              : immediateFailedFuture(new MissingFingerprintValueException(fingerprint));
        }
        return immediateFuture(bytes);
      }

      @Override
      public Stats getStats() {
        return LocalDiskFingerprintValueStore.this.getStats();
      }
    };
  }

  boolean hasAllocatedWriteBufferForTesting(String snapshotDigest) {
    synchronized (lifecycleLock) {
      SegmentNamespace ns = invNamespaces.get(snapshotDigest);
      return ns != null && ns.hasAllocatedWriteBuffer();
    }
  }

  int openSegmentHandleCountForTesting() {
    int total = chunksNamespace.openSegmentHandleCount();
    synchronized (lifecycleLock) {
      for (SegmentNamespace ns : invNamespaces.values()) {
        total += ns.openSegmentHandleCount();
      }
    }
    if (baseStore != null) {
      total += baseStore.openSegmentHandleCountForTesting();
    }
    return total;
  }

  private void ensureOpen() throws IOException {
    if (closed) {
      throw new IOException("LocalDiskFingerprintValueStore is closed");
    }
  }

  private SegmentNamespace getOrOpenInvNamespace(String snapshotDigest) throws IOException {
    synchronized (lifecycleLock) {
      if (closed) {
        throw new IOException("LocalDiskFingerprintValueStore is closed");
      }
      SegmentNamespace existing = invNamespaces.get(snapshotDigest);
      if (existing != null) {
        return existing;
      }
      Path scopeDir = invBaseDir.resolve(snapshotDigest);
      Path baseReal = baseStore != null ? baseStore.canonicalCacheDir : null;
      SegmentNamespace created =
          new SegmentNamespace(
              scopeDir,
              tmpDir,
              readOnly,
              /* pruneable= */ true,
              readOnly ? null : canonicalCacheDir,
              readOnly ? null : baseReal,
              blockCache);
      invNamespaces.put(snapshotDigest, created);
      return created;
    }
  }

  private WriteStatus putIntoNamespace(
      SegmentNamespace ns,
      @Nullable SegmentNamespace baseNs,
      boolean allowDedupFromBase,
      byte[] keyBytes,
      byte[] serializedBytes) {
    if (closed) {
      return immediateFailedWriteStatus(new IOException("LocalDiskFingerprintValueStore is closed"));
    }
    if (readOnly) {
      return immediateFailedWriteStatus(
          new IOException("Cannot write to read-only local analysis cache store"));
    }
    if (serializedBytes.length > MAX_BLOCK_RAW_BYTES) {
      return immediateFailedWriteStatus(
          new IOException(
              "Local analysis cache value exceeds max size (" + serializedBytes.length + " bytes)"));
    }
    Key128 key = Key128.of(keyBytes);
    try {
      boolean wasNovel = ns.put(key, serializedBytes, baseNs, allowDedupFromBase);
      if (wasNovel) {
        keyBytesSent.addAndGet(keyBytes.length);
        valueBytesSent.addAndGet(serializedBytes.length);
        entriesWritten.incrementAndGet();
        setBatches.incrementAndGet();
      }
      return immediateWriteStatus(wasNovel);
    } catch (IOException e) {
      return immediateFailedWriteStatus(e);
    }
  }

  @Nullable
  private byte[] readFromNamespace(
      SegmentNamespace ns, @Nullable SegmentNamespace baseNs, byte[] rawKey) throws IOException {
    getBatches.incrementAndGet();
    Key128 key = Key128.of(rawKey);
    byte[] bytes = ns.getOrNull(key);
    if (bytes != null) {
      if (baseNs != null) {
        byte[] baseBytes = baseNs.getOrNull(key);
        if (baseBytes != null && !Arrays.equals(bytes, baseBytes)) {
          throw new IOException(
              "Cross-layer immutable local analysis cache conflict in " + ns.dirName());
        }
      }
      valueBytesReceived.addAndGet(bytes.length);
      entriesFound.incrementAndGet();
      return bytes;
    }
    if (baseNs != null) {
      byte[] baseBytes = baseNs.getOrNull(key);
      if (baseBytes != null) {
        valueBytesReceived.addAndGet(baseBytes.length);
        entriesFound.incrementAndGet();
        return baseBytes;
      }
    }
    entriesNotFound.incrementAndGet();
    return null;
  }

  static int computeCrc32(byte[] data, int offset, int length) {
    CRC32 crc = new CRC32();
    crc.update(data, offset, length);
    return (int) crc.getValue();
  }

  static int computeCrc32(byte[] data) {
    return computeCrc32(data, 0, data.length);
  }

  private static byte[] zstdDecompressChecked(byte[] compressed, int rawLen, String context)
      throws IOException {
    byte[] rawOut = new byte[rawLen];
    try {
      long res = Zstd.decompress(rawOut, compressed);
      if (Zstd.isError(res) || res != rawLen) {
        throw new IOException(
            "Zstd decompression failed ("
                + context
                + "): "
                + (Zstd.isError(res)
                    ? Zstd.getErrorName(res)
                    : "size mismatch " + res + " != " + rawLen));
      }
      return rawOut;
    } catch (ZstdException e) {
      throw new IOException("Zstd decompression error (" + context + "): " + e.getMessage(), e);
    }
  }

  private static long getLongBE(byte[] b, int off) {
    return ((b[off] & 0xFFL) << 56)
        | ((b[off + 1] & 0xFFL) << 48)
        | ((b[off + 2] & 0xFFL) << 40)
        | ((b[off + 3] & 0xFFL) << 32)
        | ((b[off + 4] & 0xFFL) << 24)
        | ((b[off + 5] & 0xFFL) << 16)
        | ((b[off + 6] & 0xFFL) << 8)
        | (b[off + 7] & 0xFFL);
  }

  /**
   * Domain-separated 128-bit key stored as {@code (hi, lo, native16)}.
   *
   * <p>16-byte keys (such as Bazel's {@code PackedFingerprint}) set {@code native16=true} with zero
   * hashing CPU; variable-length keys set {@code native16=false} using SHA-256 truncated to 128
   * bits. Persisting {@code native16} in bit 31 of {@code valLen} guarantees the two domains can
   * never alias even if a caller passes {@code SHA256(x)[0..16]} as a 16-byte key.
   */
  static final class Key128 implements Comparable<Key128> {
    final long hi;
    final long lo;
    final boolean native16;

    Key128(long hi, long lo, boolean native16) {
      this.hi = hi;
      this.lo = lo;
      this.native16 = native16;
    }

    static Key128 of(byte[] rawKey) {
      if (rawKey.length == 16) {
        return new Key128(getLongBE(rawKey, 0), getLongBE(rawKey, 8), /* native16= */ true);
      }
      byte[] digest = Hashing.sha256().hashBytes(rawKey).asBytes();
      return new Key128(getLongBE(digest, 0), getLongBE(digest, 8), /* native16= */ false);
    }

    int topByte() {
      return (int) (hi >>> 56);
    }

    int domainBit() {
      return native16 ? 0 : 1;
    }

    @Override
    public int compareTo(Key128 other) {
      int c = Long.compareUnsigned(this.hi, other.hi);
      if (c != 0) {
        return c;
      }
      c = Long.compareUnsigned(this.lo, other.lo);
      if (c != 0) {
        return c;
      }
      return Integer.compare(this.domainBit(), other.domainBit());
    }

    @Override
    public int hashCode() {
      return (int) (hi ^ (hi >>> 32) ^ lo ^ (lo >>> 32)) ^ (native16 ? 0 : 0x5A5A_A5A5);
    }

    @Override
    public boolean equals(Object o) {
      return (o instanceof Key128 other)
          && this.hi == other.hi
          && this.lo == other.lo
          && this.native16 == other.native16;
    }
  }

  /** Thread-safe bounded LRU cache of decompressed payload blocks (max 128 × 256 KiB = 32 MiB). */
  private static final class BlockCache {
    private record CacheKey(long segmentId, int blockIdx) {}

    private final LinkedHashMap<CacheKey, byte[]> lru;

    BlockCache(int maxEntries) {
      this.lru =
          new LinkedHashMap<>(maxEntries + 1, 0.75f, /* accessOrder= */ true) {
            @Override
            protected boolean removeEldestEntry(Map.Entry<CacheKey, byte[]> eldest) {
              return size() > maxEntries;
            }
          };
    }

    @Nullable
    synchronized byte[] get(long segmentId, int blockIdx) {
      return lru.get(new CacheKey(segmentId, blockIdx));
    }

    synchronized void put(long segmentId, int blockIdx, byte[] rawBlock) {
      if (rawBlock.length <= BLOCK_CACHE_MAX_BLOCK_BYTES) {
        lru.put(new CacheKey(segmentId, blockIdx), rawBlock);
      }
    }

    synchronized void clear() {
      lru.clear();
    }
  }

  private record LookupHit(int blockIdx, int offsetInBlock, int valLen, int valCrc32) {}

  private record ReadResult(byte[] payload, int valCrc32) {}

  /**
   * Reference-counted read-only mmap view of an immutable {@code SKY5} packfile.
   *
   * <p>Holds zero per-entry Java heap objects and closes the {@link FileChannel} before handing out
   * the mapping. All lookup+payload reads execute under a single {@link #tryRetain()}/{@link
   * #release()} window so concurrent close/compaction can never interrupt mid-read or cause UAF.
   */
  private static final class MappedSegment implements Closeable {
    final String name;
    final Path path;
    final long segmentId;
    final long blockTableOffset;
    final int blockCount;
    final long prefixDirOffset;
    final long indexOffset;
    final int entryCount;

    private final Arena arena;
    private final MemorySegment seg;
    private final BlockCache blockCache;
    private final AtomicInteger refCount = new AtomicInteger(1);
    private final AtomicBoolean closing = new AtomicBoolean(false);

    static MappedSegment open(Path segPath, BlockCache blockCache) throws IOException {
      Arena arena = Arena.ofShared();
      boolean transferred = false;
      try {
        MemorySegment seg;
        long size;
        try (FileChannel ch = FileChannel.open(segPath, StandardOpenOption.READ)) {
          size = ch.size();
          if (size < FOOTER_BYTES) {
            throw new IOException(
                "Truncated SKY5 local analysis cache segment (" + size + " bytes) in " + segPath);
          }
          seg = ch.map(FileChannel.MapMode.READ_ONLY, 0, size, arena);
        }
        // FileChannel is already cleanly closed before we validate and transfer Arena ownership.
        long footerOff = size - FOOTER_BYTES;

        byte[] footerHead = new byte[28];
        MemorySegment.copy(seg, ValueLayout.JAVA_BYTE, footerOff, footerHead, 0, 28);
        int expectedFooterCrc = seg.get(JAVA_INT_BE, footerOff + 28);
        if (computeCrc32(footerHead) != expectedFooterCrc) {
          throw new IOException("Corrupt SKY5 segment footer CRC32 in " + segPath);
        }
        long blockTableOffset = seg.get(JAVA_LONG_BE, footerOff);
        int blockCount = seg.get(JAVA_INT_BE, footerOff + 8);
        int entryCount = seg.get(JAVA_INT_BE, footerOff + 12);
        int expectedMetaCrc = seg.get(JAVA_INT_BE, footerOff + 16);
        int formatFlags = seg.get(JAVA_INT_BE, footerOff + 20);
        int magic = seg.get(JAVA_INT_BE, footerOff + 24);

        if (magic != SEGMENT_MAGIC
            || formatFlags != 0
            || blockTableOffset < 0
            || blockCount < 0
            || blockCount > MAX_BLOCK_COUNT
            || entryCount < 0
            || entryCount > MAX_INDEX_ENTRIES) {
          throw new IOException("Corrupt SKY5 segment header/footer fields in " + segPath);
        }
        long blockTableBytes = (long) blockCount * BLOCK_ENTRY_BYTES;
        long indexBytes = (long) entryCount * INDEX_ENTRY_BYTES;
        long totalMetaBytes = blockTableBytes + PREFIX_DIR_BYTES + indexBytes;
        if (blockTableOffset > footerOff || totalMetaBytes != (footerOff - blockTableOffset)) {
          throw new IOException("Corrupt SKY5 segment layout bounds in " + segPath);
        }

        CRC32 metaCrc = new CRC32();
        byte[] crcBuf = new byte[64 * 1024];
        long pos = blockTableOffset;
        while (pos < footerOff) {
          int chunk = (int) Math.min(crcBuf.length, footerOff - pos);
          MemorySegment.copy(seg, ValueLayout.JAVA_BYTE, pos, crcBuf, 0, chunk);
          metaCrc.update(crcBuf, 0, chunk);
          pos += chunk;
        }
        if ((int) metaCrc.getValue() != expectedMetaCrc) {
          throw new IOException("Corrupt SKY5 segment metadata CRC32 in " + segPath);
        }

        for (int b = 0; b < blockCount; b++) {
          long bOff = blockTableOffset + (long) b * BLOCK_ENTRY_BYTES;
          long fileOffset = seg.get(JAVA_LONG_BE, bOff);
          int storedLen = seg.get(JAVA_INT_BE, bOff + 8);
          int rawLen = seg.get(JAVA_INT_BE, bOff + 12);
          int flags = seg.get(JAVA_INT_BE, bOff + 20);
          if (fileOffset < 0
              || storedLen < 0
              || rawLen < 0
              || rawLen > MAX_BLOCK_RAW_BYTES
              || fileOffset > blockTableOffset
              || storedLen > blockTableOffset - fileOffset
              || (flags != BLOCK_FLAG_RAW && flags != BLOCK_FLAG_ZSTD)
              || (flags == BLOCK_FLAG_RAW && storedLen != rawLen)
              // Writer only sets ZSTD when compressed size < 90% of rawLen, so storedLen <= rawLen.
              || (flags == BLOCK_FLAG_ZSTD && (storedLen == 0 || storedLen > rawLen))) {
            throw new IOException("Corrupt SKY5 block descriptor " + b + " in " + segPath);
          }
        }

        long prefixDirOffset = blockTableOffset + blockTableBytes;
        int prevBucketStart = seg.get(JAVA_INT_BE, prefixDirOffset);
        if (prevBucketStart != 0) {
          throw new IOException("Corrupt SKY5 prefix directory start in " + segPath);
        }
        for (int i = 1; i < PREFIX_DIR_ENTRIES; i++) {
          int cur = seg.get(JAVA_INT_BE, prefixDirOffset + (long) i * 4);
          if (cur < prevBucketStart || cur > entryCount) {
            throw new IOException("Corrupt SKY5 prefix directory entry " + i + " in " + segPath);
          }
          prevBucketStart = cur;
        }
        if (prevBucketStart != entryCount) {
          throw new IOException("Corrupt SKY5 prefix directory end in " + segPath);
        }

        long indexOffset = prefixDirOffset + PREFIX_DIR_BYTES;
        long prevHi = 0;
        long prevLo = 0;
        int prevDomain = 0;
        for (int i = 0; i < entryCount; i++) {
          long eOff = indexOffset + (long) i * INDEX_ENTRY_BYTES;
          long keyHi = seg.get(JAVA_LONG_BE, eOff);
          long keyLo = seg.get(JAVA_LONG_BE, eOff + 8);
          int blockIdx = seg.get(JAVA_INT_BE, eOff + 16);
          int offsetInBlock = seg.get(JAVA_INT_BE, eOff + 20);
          int valLenAndDomain = seg.get(JAVA_INT_BE, eOff + 24);
          int valCrc32 = seg.get(JAVA_INT_BE, eOff + 28);
          int domain = (valLenAndDomain & KEY_HASHED_FLAG) != 0 ? 1 : 0;
          int valLen = valLenAndDomain & VAL_LEN_MASK;

          if (i > 0) {
            int cmp = Long.compareUnsigned(prevHi, keyHi);
            if (cmp == 0) {
              cmp = Long.compareUnsigned(prevLo, keyLo);
            }
            if (cmp == 0) {
              cmp = Integer.compare(prevDomain, domain);
            }
            if (cmp >= 0) {
              throw new IOException(
                  "Corrupt SKY5 index order/duplicate at entry " + i + " in " + segPath);
            }
          }
          int bucket = (int) (keyHi >>> 56);
          int bStart = seg.get(JAVA_INT_BE, prefixDirOffset + (long) bucket * 4);
          int bEnd = seg.get(JAVA_INT_BE, prefixDirOffset + (long) (bucket + 1) * 4);
          if (i < bStart || i >= bEnd) {
            throw new IOException(
                "Corrupt SKY5 prefix bucket mismatch at entry " + i + " in " + segPath);
          }
          if (blockIdx == EMPTY_VALUE_BLOCK_IDX) {
            if (offsetInBlock != 0 || valLen != 0 || valCrc32 != 0) {
              throw new IOException(
                  "Corrupt SKY5 empty-value descriptor at entry " + i + " in " + segPath);
            }
          } else {
            if (blockIdx < 0
                || blockIdx >= blockCount
                || offsetInBlock < 0
                || valLen < 0
                || valLen > MAX_BLOCK_RAW_BYTES) {
              throw new IOException("Corrupt SKY5 index bounds at entry " + i + " in " + segPath);
            }
            long bOff = blockTableOffset + (long) blockIdx * BLOCK_ENTRY_BYTES;
            int rawLen = seg.get(JAVA_INT_BE, bOff + 12);
            if (offsetInBlock > rawLen || valLen > rawLen - offsetInBlock) {
              throw new IOException("Corrupt SKY5 value bounds at entry " + i + " in " + segPath);
            }
          }
          prevHi = keyHi;
          prevLo = keyLo;
          prevDomain = domain;
        }

        MappedSegment ms =
            new MappedSegment(
                segPath.getFileName().toString(),
                segPath,
                NEXT_SEGMENT_ID.getAndIncrement(),
                blockTableOffset,
                blockCount,
                prefixDirOffset,
                indexOffset,
                entryCount,
                arena,
                seg,
                blockCache);
        transferred = true;
        return ms;
      } finally {
        if (!transferred) {
          arena.close();
        }
      }
    }

    private MappedSegment(
        String name,
        Path path,
        long segmentId,
        long blockTableOffset,
        int blockCount,
        long prefixDirOffset,
        long indexOffset,
        int entryCount,
        Arena arena,
        MemorySegment seg,
        BlockCache blockCache) {
      this.name = name;
      this.path = path;
      this.segmentId = segmentId;
      this.blockTableOffset = blockTableOffset;
      this.blockCount = blockCount;
      this.prefixDirOffset = prefixDirOffset;
      this.indexOffset = indexOffset;
      this.entryCount = entryCount;
      this.arena = arena;
      this.seg = seg;
      this.blockCache = blockCache;
    }

    boolean isOpen() {
      return !closing.get() && refCount.get() > 0;
    }

    boolean tryRetain() {
      while (true) {
        int cur = refCount.get();
        if (cur <= 0) {
          return false;
        }
        if (refCount.compareAndSet(cur, cur + 1)) {
          return true;
        }
      }
    }

    void release() {
      if (refCount.decrementAndGet() == 0) {
        arena.close();
      }
    }

    @Override
    public void close() {
      if (closing.compareAndSet(false, true)) {
        release();
      }
    }

    /**
     * Atomically searches for {@code key} and reads its verified payload using a caller-held
     * {@link #tryRetain()} reference. Returns {@code null} if {@code key} is absent.
     */
    @Nullable
    ReadResult lookupAndReadRetained(Key128 key) throws IOException {
      LookupHit hit = lookupRetained(key);
      if (hit == null) {
        return null;
      }
      return new ReadResult(readPayloadRetained(hit), hit.valCrc32());
    }

    /**
     * Searches for {@code key} and checks it against {@code expectedBytes}/{@code expectedCrc}
     * using a caller-held {@link #tryRetain()} reference.
     */
    boolean verifyAbsentOrEqualRetained(
        Key128 key, byte[] expectedBytes, int expectedCrc, String dirName) throws IOException {
      LookupHit hit = lookupRetained(key);
      if (hit == null) {
        return false;
      }
      if (hit.valLen() != expectedBytes.length || hit.valCrc32() != expectedCrc) {
        throw new IOException("Immutable local analysis cache record conflict in " + dirName);
      }
      byte[] actual = readPayloadRetained(hit);
      if (!Arrays.equals(actual, expectedBytes)) {
        throw new IOException("Immutable local analysis cache payload conflict in " + dirName);
      }
      return true;
    }

    /**
     * Verifies every block's decompression + {@code rawCrc32} and every index entry's {@code
     * valCrc32} without polluting the shared block cache. Used to validate compacted replacement
     * packs before authorizing removal of original segments.
     */
    void verifyAllBlocksAndValues() throws IOException {
      if (!tryRetain()) {
        throw new IOException("MappedSegment closed during validation: " + name);
      }
      try {
        BitSet verifiedBlocks = new BitSet(blockCount);
        int cachedBlockIdx = -2;
        byte[] cachedRawBlock = null;
        for (int i = 0; i < entryCount; i++) {
          LookupHit hit = readHitAtRetained(i);
          if (hit.blockIdx() == EMPTY_VALUE_BLOCK_IDX) {
            if (hit.valLen() != 0 || hit.valCrc32() != 0) {
              throw new IOException("Corrupt empty SKY5 entry " + i + " in " + name);
            }
            continue;
          }
          if (hit.blockIdx() != cachedBlockIdx) {
            cachedRawBlock = decodeAndVerifyBlockNoCacheRetained(hit.blockIdx());
            verifiedBlocks.set(hit.blockIdx());
            cachedBlockIdx = hit.blockIdx();
          }
          int actualCrc = computeCrc32(cachedRawBlock, hit.offsetInBlock(), hit.valLen());
          if (actualCrc != hit.valCrc32()) {
            throw new IOException(
                "CRC32 mismatch validating SKY5 entry " + i + " in " + name);
          }
        }
        for (int b = verifiedBlocks.nextClearBit(0);
            b >= 0 && b < blockCount;
            b = verifiedBlocks.nextClearBit(b + 1)) {
          decodeAndVerifyBlockNoCacheRetained(b);
        }
      } finally {
        release();
      }
    }

    private byte[] decodeAndVerifyBlockNoCacheRetained(int blockIdx) throws IOException {
      long bOff = blockTableOffset + (long) blockIdx * BLOCK_ENTRY_BYTES;
      long fileOffset = seg.get(JAVA_LONG_BE, bOff);
      int storedLen = seg.get(JAVA_INT_BE, bOff + 8);
      int rawLen = seg.get(JAVA_INT_BE, bOff + 12);
      int rawCrc32 = seg.get(JAVA_INT_BE, bOff + 16);
      int flags = seg.get(JAVA_INT_BE, bOff + 20);
      byte[] stored = new byte[storedLen];
      if (storedLen > 0) {
        MemorySegment.copy(seg, ValueLayout.JAVA_BYTE, fileOffset, stored, 0, storedLen);
      }
      byte[] rawBlock =
          flags == BLOCK_FLAG_RAW
              ? stored
              : zstdDecompressChecked(stored, rawLen, name + "#" + blockIdx);
      if (computeCrc32(rawBlock) != rawCrc32) {
        throw new IOException("CRC32 mismatch validating block " + blockIdx + " in " + name);
      }
      return rawBlock;
    }

    @Nullable
    private LookupHit lookupRetained(Key128 key) {
      if (entryCount == 0) {
        return null;
      }
      int bucket = key.topByte();
      int lo = seg.get(JAVA_INT_BE, prefixDirOffset + (long) bucket * 4);
      int hi = seg.get(JAVA_INT_BE, prefixDirOffset + (long) (bucket + 1) * 4) - 1;
      int keyDomain = key.domainBit();
      while (lo <= hi) {
        int mid = (lo + hi) >>> 1;
        long eOff = indexOffset + (long) mid * INDEX_ENTRY_BYTES;
        long midHi = seg.get(JAVA_LONG_BE, eOff);
        int cmp = Long.compareUnsigned(midHi, key.hi);
        if (cmp == 0) {
          long midLo = seg.get(JAVA_LONG_BE, eOff + 8);
          cmp = Long.compareUnsigned(midLo, key.lo);
        }
        int valLenAndDomain = 0;
        if (cmp == 0) {
          valLenAndDomain = seg.get(JAVA_INT_BE, eOff + 24);
          int midDomain = (valLenAndDomain & KEY_HASHED_FLAG) != 0 ? 1 : 0;
          cmp = Integer.compare(midDomain, keyDomain);
        }
        if (cmp < 0) {
          lo = mid + 1;
        } else if (cmp > 0) {
          hi = mid - 1;
        } else {
          return new LookupHit(
              seg.get(JAVA_INT_BE, eOff + 16),
              seg.get(JAVA_INT_BE, eOff + 20),
              valLenAndDomain & VAL_LEN_MASK,
              seg.get(JAVA_INT_BE, eOff + 28));
        }
      }
      return null;
    }

    Key128 readKeyAtRetained(int entryIdx) {
      long eOff = indexOffset + (long) entryIdx * INDEX_ENTRY_BYTES;
      long hi = seg.get(JAVA_LONG_BE, eOff);
      long lo = seg.get(JAVA_LONG_BE, eOff + 8);
      int valLenAndDomain = seg.get(JAVA_INT_BE, eOff + 24);
      boolean native16 = (valLenAndDomain & KEY_HASHED_FLAG) == 0;
      return new Key128(hi, lo, native16);
    }

    LookupHit readHitAtRetained(int entryIdx) {
      long eOff = indexOffset + (long) entryIdx * INDEX_ENTRY_BYTES;
      int valLenAndDomain = seg.get(JAVA_INT_BE, eOff + 24);
      return new LookupHit(
          seg.get(JAVA_INT_BE, eOff + 16),
          seg.get(JAVA_INT_BE, eOff + 20),
          valLenAndDomain & VAL_LEN_MASK,
          seg.get(JAVA_INT_BE, eOff + 28));
    }

    byte[] readPayloadRetained(LookupHit hit) throws IOException {
      if (hit.blockIdx() == EMPTY_VALUE_BLOCK_IDX) {
        return EMPTY_BYTES;
      }
      long bOff = blockTableOffset + (long) hit.blockIdx() * BLOCK_ENTRY_BYTES;
      long fileOffset = seg.get(JAVA_LONG_BE, bOff);
      int storedLen = seg.get(JAVA_INT_BE, bOff + 8);
      int rawLen = seg.get(JAVA_INT_BE, bOff + 12);
      int rawCrc32 = seg.get(JAVA_INT_BE, bOff + 16);
      int flags = seg.get(JAVA_INT_BE, bOff + 20);

      byte[] value = new byte[hit.valLen()];
      if (flags == BLOCK_FLAG_RAW) {
        if (hit.valLen() > 0) {
          MemorySegment.copy(
              seg, ValueLayout.JAVA_BYTE, fileOffset + hit.offsetInBlock(), value, 0, hit.valLen());
        }
      } else {
        byte[] rawBlock = blockCache.get(segmentId, hit.blockIdx());
        if (rawBlock == null) {
          byte[] compressed = new byte[storedLen];
          MemorySegment.copy(seg, ValueLayout.JAVA_BYTE, fileOffset, compressed, 0, storedLen);
          rawBlock = zstdDecompressChecked(compressed, rawLen, name + "#" + hit.blockIdx());
          if (computeCrc32(rawBlock) != rawCrc32) {
            throw new IOException(
                "CRC32 mismatch on decompressed block " + hit.blockIdx() + " in " + name);
          }
          blockCache.put(segmentId, hit.blockIdx(), rawBlock);
        }
        if (hit.valLen() > 0) {
          System.arraycopy(rawBlock, hit.offsetInBlock(), value, 0, hit.valLen());
        }
      }
      if (computeCrc32(value) != hit.valCrc32()) {
        throw new IOException("CRC32 mismatch reading SKY5 value in " + name);
      }
      return value;
    }
  }

  /**
   * True O(1)-heap streaming {@code SKY5} writer used by K-way compaction. Spools 24-byte block
   * descriptors and already-sorted 32-byte index entries directly to temporary files in {@code
   * tmpDir} and streams the assembled metadata + incremental CRC32 into the final packfile.
   */
  private static final class StreamingCompactionWriter implements Closeable {
    private final Path dir;
    private final Path tmpDir;
    @Nullable private final Path expectedRoot;
    @Nullable private final Path forbiddenBase;
    private final BlockCache blockCache;

    private final Path packTmp;
    private final Path blkTmp;
    private final Path idxTmp;
    private FileChannel packCh;
    private FileChannel blkCh;
    private FileChannel idxCh;

    private final byte[] rawBlockBuf = new byte[BLOCK_TARGET_BYTES];
    private int rawBlockLen = 0;
    private long packFileSize = 0;
    private int blockCount = 0;
    private int entryCount = 0;
    private final int[] prefixCounts = new int[PREFIX_DIR_ENTRIES];
    private final ByteBuffer blkBuf = ByteBuffer.allocate(BLOCK_ENTRY_BYTES).order(ByteOrder.BIG_ENDIAN);
    private final ByteBuffer idxBuf = ByteBuffer.allocate(INDEX_ENTRY_BYTES).order(ByteOrder.BIG_ENDIAN);

    StreamingCompactionWriter(
        Path dir,
        Path tmpDir,
        @Nullable Path expectedRoot,
        @Nullable Path forbiddenBase,
        BlockCache blockCache)
        throws IOException {
      this.dir = dir;
      this.tmpDir = tmpDir;
      this.expectedRoot = expectedRoot;
      this.forbiddenBase = forbiddenBase;
      this.blockCache = blockCache;
      if (expectedRoot != null) {
        validateWritablePathNoCreate(dir, expectedRoot, forbiddenBase);
        ensureWritableContainedDirectory(tmpDir, expectedRoot, forbiddenBase);
      } else {
        Files.createDirectories(tmpDir);
      }
      String id = UUID.randomUUID().toString();
      this.packTmp = tmpDir.resolve("compact-seg-" + id + ".pack.tmp");
      this.blkTmp = tmpDir.resolve("compact-blk-" + id + ".tmp");
      this.idxTmp = tmpDir.resolve("compact-idx-" + id + ".tmp");
      try {
        this.packCh =
            FileChannel.open(
                packTmp,
                StandardOpenOption.CREATE_NEW,
                StandardOpenOption.READ,
                StandardOpenOption.WRITE);
        this.blkCh =
            FileChannel.open(
                blkTmp,
                StandardOpenOption.CREATE_NEW,
                StandardOpenOption.READ,
                StandardOpenOption.WRITE);
        this.idxCh =
            FileChannel.open(
                idxTmp,
                StandardOpenOption.CREATE_NEW,
                StandardOpenOption.READ,
                StandardOpenOption.WRITE);
      } catch (IOException | RuntimeException e) {
        close();
        throw e;
      }
    }

    void appendSortedEntry(Key128 key, byte[] payload, int valCrc32) throws IOException {
      if (entryCount >= MAX_INDEX_ENTRIES) {
        throw new PackLimitExceededException(
            "Compacted SKY5 entry count exceeds limit: " + MAX_INDEX_ENTRIES);
      }
      int blockIdx;
      int offsetInBlock;
      if (payload.length == 0) {
        blockIdx = EMPTY_VALUE_BLOCK_IDX;
        offsetInBlock = 0;
        valCrc32 = 0;
      } else if (payload.length > BLOCK_TARGET_BYTES) {
        if (rawBlockLen > 0) {
          flushCurrentRawBlock();
        }
        blockIdx = blockCount;
        offsetInBlock = 0;
        writeBlock(payload, payload.length);
      } else {
        if (rawBlockLen + payload.length > BLOCK_TARGET_BYTES) {
          flushCurrentRawBlock();
        }
        blockIdx = blockCount;
        offsetInBlock = rawBlockLen;
        System.arraycopy(payload, 0, rawBlockBuf, rawBlockLen, payload.length);
        rawBlockLen += payload.length;
      }

      idxBuf.clear();
      idxBuf.putLong(key.hi);
      idxBuf.putLong(key.lo);
      idxBuf.putInt(blockIdx);
      idxBuf.putInt(offsetInBlock);
      idxBuf.putInt(payload.length | (key.native16 ? 0 : KEY_HASHED_FLAG));
      idxBuf.putInt(valCrc32);
      idxBuf.flip();
      writeFullyAppend(idxCh, idxBuf);
      prefixCounts[key.topByte() + 1]++;
      entryCount++;
    }

    private void flushCurrentRawBlock() throws IOException {
      if (rawBlockLen == 0) {
        return;
      }
      writeBlock(rawBlockBuf, rawBlockLen);
      rawBlockLen = 0;
    }

    private void writeBlock(byte[] src, int rawLen) throws IOException {
      if (blockCount >= MAX_BLOCK_COUNT) {
        throw new PackLimitExceededException(
            "Compacted SKY5 block count exceeds limit: " + MAX_BLOCK_COUNT);
      }
      int rawCrc = computeCrc32(src, 0, rawLen);
      long fileOffset = packFileSize;
      int flags = BLOCK_FLAG_RAW;
      byte[] toWrite = src;
      int storedLen = rawLen;

      if (rawLen >= 64) {
        try {
          long maxDstLong = Zstd.compressBound(rawLen);
          if (maxDstLong <= MAX_BLOCK_RAW_BYTES) {
            byte[] compressed = new byte[(int) maxDstLong];
            long compRes =
                Zstd.compressByteArray(
                    compressed, 0, compressed.length, src, 0, rawLen, ZSTD_COMPRESSION_LEVEL);
            if (!Zstd.isError(compRes) && compRes > 0 && compRes < (long) rawLen * 9 / 10) {
              flags = BLOCK_FLAG_ZSTD;
              toWrite = compressed;
              storedLen = (int) compRes;
            }
          }
        } catch (ZstdException ignored) {
          // Fall back cleanly to uncompressed raw block.
        }
      }

      SegmentNamespace.writeFully(packCh, ByteBuffer.wrap(toWrite, 0, storedLen), fileOffset);
      packFileSize += storedLen;
      blkBuf.clear();
      blkBuf.putLong(fileOffset);
      blkBuf.putInt(storedLen);
      blkBuf.putInt(rawLen);
      blkBuf.putInt(rawCrc);
      blkBuf.putInt(flags);
      blkBuf.flip();
      writeFullyAppend(blkCh, blkBuf);
      blockCount++;
    }

    MappedSegment finishAndPublish() throws IOException {
      flushCurrentRawBlock();
      for (int i = 1; i < PREFIX_DIR_ENTRIES; i++) {
        prefixCounts[i] += prefixCounts[i - 1];
      }

      long blockTableOffset = packFileSize;
      long outPos = blockTableOffset;
      CRC32 metaCrc = new CRC32();
      byte[] copyBuf = new byte[64 * 1024];

      // 1. Stream block table from blkCh -> packCh.
      outPos = streamFileWithCrc(blkCh, packCh, outPos, copyBuf, metaCrc);

      // 2. Write 257-entry prefix directory.
      byte[] prefixBytes = new byte[PREFIX_DIR_BYTES];
      ByteBuffer pb = ByteBuffer.wrap(prefixBytes).order(ByteOrder.BIG_ENDIAN);
      for (int i = 0; i < PREFIX_DIR_ENTRIES; i++) {
        pb.putInt(prefixCounts[i]);
      }
      metaCrc.update(prefixBytes);
      SegmentNamespace.writeFully(packCh, ByteBuffer.wrap(prefixBytes), outPos);
      outPos += PREFIX_DIR_BYTES;

      // 3. Stream sorted index from idxCh -> packCh.
      outPos = streamFileWithCrc(idxCh, packCh, outPos, copyBuf, metaCrc);

      // 4. Write 32-byte checksummed SKY5 footer.
      byte[] footer = new byte[FOOTER_BYTES];
      ByteBuffer fb = ByteBuffer.wrap(footer).order(ByteOrder.BIG_ENDIAN);
      fb.putLong(blockTableOffset);
      fb.putInt(blockCount);
      fb.putInt(entryCount);
      fb.putInt((int) metaCrc.getValue());
      fb.putInt(0);
      fb.putInt(SEGMENT_MAGIC);
      fb.putInt(computeCrc32(footer, 0, 28));
      SegmentNamespace.writeFully(packCh, ByteBuffer.wrap(footer), outPos);

      packCh.force(/* metaData= */ true);
      packCh.close();
      packCh = null;
      closeTempSpools();

      // Validate staged packfile structure AND every block/value CRC BEFORE atomic rename.
      try (MappedSegment verified = MappedSegment.open(packTmp, blockCache)) {
        verified.verifyAllBlocksAndValues();
      }

      String finalName = "seg-" + UUID.randomUUID() + ".pack";
      Path finalPath = dir.resolve(finalName);
      if (expectedRoot != null) {
        ensureWritableContainedDirectory(tmpDir, expectedRoot, forbiddenBase);
        ensureWritableContainedDirectory(dir, expectedRoot, forbiddenBase);
      } else {
        boolean existed = Files.exists(dir, LinkOption.NOFOLLOW_LINKS);
        Files.createDirectories(dir);
        if (!existed && dir.getParent() != null) {
          syncDirectoryRequired(dir.getParent());
        }
      }
      Files.move(packTmp, finalPath, StandardCopyOption.ATOMIC_MOVE);
      syncDirectoryRequired(dir);
      return MappedSegment.open(finalPath, blockCache);
    }

    private static long streamFileWithCrc(
        FileChannel src, FileChannel dst, long dstPos, byte[] copyBuf, CRC32 crc)
        throws IOException {
      long srcSize = src.size();
      long srcPos = 0;
      long outPos = dstPos;
      while (srcPos < srcSize) {
        int chunk = (int) Math.min(copyBuf.length, srcSize - srcPos);
        SegmentNamespace.readFully(src, ByteBuffer.wrap(copyBuf, 0, chunk), srcPos);
        crc.update(copyBuf, 0, chunk);
        SegmentNamespace.writeFully(dst, ByteBuffer.wrap(copyBuf, 0, chunk), outPos);
        srcPos += chunk;
        outPos += chunk;
      }
      return outPos;
    }

    private static void writeFullyAppend(FileChannel ch, ByteBuffer src) throws IOException {
      int zeroProgress = 0;
      while (src.hasRemaining()) {
        int n = ch.write(src);
        if (n <= 0) {
          if (++zeroProgress >= MAX_ZERO_PROGRESS_ATTEMPTS) {
            throw new IOException("Zero-progress spool write during compaction");
          }
          Thread.yield();
          continue;
        }
        zeroProgress = 0;
      }
    }

    private void closeTempSpools() {
      if (blkCh != null) {
        try {
          blkCh.close();
        } catch (IOException ignored) {
        }
        blkCh = null;
      }
      if (idxCh != null) {
        try {
          idxCh.close();
        } catch (IOException ignored) {
        }
        idxCh = null;
      }
      try {
        Files.deleteIfExists(blkTmp);
      } catch (IOException ignored) {
      }
      try {
        Files.deleteIfExists(idxTmp);
      } catch (IOException ignored) {
      }
    }

    @Override
    public void close() {
      if (packCh != null) {
        try {
          packCh.close();
        } catch (IOException ignored) {
        }
        packCh = null;
      }
      try {
        Files.deleteIfExists(packTmp);
      } catch (IOException ignored) {
      }
      closeTempSpools();
    }
  }

  private record BlockMeta(long fileOffset, int storedLen, int rawLen, int rawCrc32, int flags) {}

  private static final class StagedRecord {
    final Key128 key;
    final int blockIdx;
    final int offsetInBlock;
    final int valLen;
    final int valCrc32;

    StagedRecord(Key128 key, int blockIdx, int offsetInBlock, int valLen, int valCrc32) {
      this.key = key;
      this.blockIdx = blockIdx;
      this.offsetInBlock = offsetInBlock;
      this.valLen = valLen;
      this.valCrc32 = valCrc32;
    }
  }

  /**
   * Manages immutable mmap'd {@code SKY5} packfiles plus one transaction-isolated block-compressed
   * staging writer for a single namespace ({@code v5/chunks} or {@code v5/inv/<snapshotDigest>}).
   */
  private static final class SegmentNamespace implements Closeable {
    private final Path dir;
    @Nullable private final Path tmpDir;
    private final boolean readOnly;
    private final boolean pruneable;
    @Nullable private final Path expectedRoot;
    @Nullable private final Path forbiddenBase;
    private final BlockCache blockCache;

    private volatile ImmutableList<MappedSegment> loadedSegments = ImmutableList.of();
    private final Object writeLock = new Object();
    private volatile boolean closed = false;

    @Nullable private Path stagingPath;
    @Nullable private FileChannel stagingChannel;
    private long stagingFileSize = 0;
    @Nullable private byte[] rawBlockBuf;
    private int rawBlockLen = 0;
    private List<BlockMeta> stagedBlocks = new ArrayList<>();
    private List<StagedRecord> stagedRecords = new ArrayList<>();
    private Map<Key128, StagedRecord> stagedIndex = new HashMap<>();
    private Set<String> deduplicatedBaseSegments = new HashSet<>();

    SegmentNamespace(
        Path dir,
        @Nullable Path tmpDir,
        boolean readOnly,
        boolean pruneable,
        @Nullable Path expectedRoot,
        @Nullable Path forbiddenBase,
        BlockCache blockCache) {
      this.dir = dir;
      this.tmpDir = tmpDir;
      this.readOnly = readOnly;
      this.pruneable = pruneable;
      this.expectedRoot = expectedRoot;
      this.forbiddenBase = forbiddenBase;
      this.blockCache = blockCache;
    }

    String dirName() {
      return dir.getFileName() != null ? dir.getFileName().toString() : dir.toString();
    }

    boolean hasAllocatedWriteBuffer() {
      synchronized (writeLock) {
        return rawBlockBuf != null;
      }
    }

    boolean hasActiveStaging() {
      synchronized (writeLock) {
        return stagingChannel != null || !stagedRecords.isEmpty();
      }
    }

    int loadedSegmentCount() {
      return loadedSegments.size();
    }

    int openSegmentHandleCount() {
      int count = 0;
      for (MappedSegment seg : loadedSegments) {
        if (seg.isOpen()) {
          count++;
        }
      }
      return count;
    }

    ImmutableList<String> getLoadedSegmentNamesSorted() {
      ImmutableList<MappedSegment> snap = loadedSegments;
      List<String> names = new ArrayList<>(snap.size());
      for (MappedSegment seg : snap) {
        names.add(seg.name);
      }
      names.sort(String::compareTo);
      return ImmutableList.copyOf(names);
    }

    void refresh() throws IOException {
      synchronized (writeLock) {
        refreshLocked();
      }
    }

    private void refreshLocked() throws IOException {
      if (closed) {
        throw new IOException("Local analysis cache namespace is closed: " + dirName());
      }
      if (!Files.isDirectory(dir)) {
        resetLoadedSegmentsLocked();
        return;
      }
      List<Path> allOnDisk = new ArrayList<>();
      Set<String> onDiskNames = new HashSet<>();
      try (DirectoryStream<Path> stream = Files.newDirectoryStream(dir, "seg-*.pack")) {
        for (Path p : stream) {
          allOnDisk.add(p);
          onDiskNames.add(p.getFileName().toString());
        }
      } catch (DirectoryIteratorException e) {
        throw e.getCause();
      }
      allOnDisk.sort(Path::compareTo);

      ImmutableList<MappedSegment> existing = loadedSegments;
      Set<String> existingNames = new HashSet<>(existing.size());
      boolean vanished = false;
      for (MappedSegment seg : existing) {
        existingNames.add(seg.name);
        if (!onDiskNames.contains(seg.name)) {
          vanished = true;
        }
      }
      if (vanished) {
        List<MappedSegment> reloaded = new ArrayList<>(allOnDisk.size());
        try {
          for (Path p : allOnDisk) {
            reloaded.add(MappedSegment.open(p, blockCache));
          }
        } catch (IOException | RuntimeException e) {
          for (MappedSegment m : reloaded) {
            m.close();
          }
          throw e;
        }
        loadedSegments = ImmutableList.copyOf(reloaded);
        for (MappedSegment old : existing) {
          old.close();
        }
        return;
      }

      List<MappedSegment> added = new ArrayList<>();
      try {
        for (Path p : allOnDisk) {
          if (!existingNames.contains(p.getFileName().toString())) {
            added.add(MappedSegment.open(p, blockCache));
          }
        }
      } catch (IOException | RuntimeException e) {
        for (MappedSegment m : added) {
          m.close();
        }
        throw e;
      }
      if (!added.isEmpty()) {
        List<MappedSegment> combined = new ArrayList<>(existing.size() + added.size());
        combined.addAll(existing);
        combined.addAll(added);
        loadedSegments = ImmutableList.copyOf(combined);
      }
    }

    private void resetLoadedSegmentsLocked() {
      ImmutableList<MappedSegment> old = loadedSegments;
      if (old.isEmpty()) {
        return;
      }
      loadedSegments = ImmutableList.of();
      for (MappedSegment seg : old) {
        seg.close();
      }
    }

    /**
     * Atomically retains a consistent snapshot of all currently loaded segments, retrying if
     * concurrent compaction/refresh rotates membership mid-acquisition. Eliminates spurious read
     * failures during content-preserving compaction and aligns directly with the TLA+ model.
     */
    private List<MappedSegment> retainActiveSnapshot() throws IOException {
      for (int attempt = 0; attempt < 64; attempt++) {
        if (closed) {
          throw new IOException("Local analysis cache namespace is closed: " + dirName());
        }
        ImmutableList<MappedSegment> snap = loadedSegments;
        if (snap.isEmpty()) {
          return List.of();
        }
        List<MappedSegment> retained = new ArrayList<>(snap.size());
        boolean allRetained = true;
        for (int i = 0; i < snap.size(); i++) {
          MappedSegment seg = snap.get(i);
          if (!seg.tryRetain()) {
            allRetained = false;
            break;
          }
          retained.add(seg);
        }
        if (allRetained) {
          return retained;
        }
        for (MappedSegment r : retained) {
          r.release();
        }
      }
      throw new IOException(
          "Concurrent segment rotation prevented snapshot retention in " + dirName());
    }

    private static void releaseAll(List<MappedSegment> retained) {
      for (int i = 0; i < retained.size(); i++) {
        retained.get(i).release();
      }
    }

    @Nullable
    byte[] getOrNull(Key128 key) throws IOException {
      List<MappedSegment> segs = retainActiveSnapshot();
      try {
        byte[] foundBytes = null;
        int foundCrc = 0;
        for (int i = 0; i < segs.size(); i++) {
          ReadResult rr = segs.get(i).lookupAndReadRetained(key);
          if (rr == null) {
            continue;
          }
          if (foundBytes == null) {
            foundBytes = rr.payload();
            foundCrc = rr.valCrc32();
          } else {
            if (rr.payload().length != foundBytes.length || rr.valCrc32() != foundCrc) {
              throw new IOException(
                  "Conflicting immutable local analysis cache record in " + dirName());
            }
            if (!Arrays.equals(foundBytes, rr.payload())) {
              throw new IOException(
                  "Conflicting immutable local analysis cache payload in " + dirName());
            }
          }
        }
        return foundBytes;
      } finally {
        releaseAll(segs);
      }
    }

    boolean verifyAbsentOrEqual(Key128 key, byte[] expectedBytes, int expectedCrc)
        throws IOException {
      return verifyAbsentOrEqualAndFindSegment(key, expectedBytes, expectedCrc) != null;
    }

    @Nullable
    String verifyAbsentOrEqualAndFindSegment(Key128 key, byte[] expectedBytes, int expectedCrc)
        throws IOException {
      List<MappedSegment> segs = retainActiveSnapshot();
      try {
        String matchedSeg = null;
        for (int i = 0; i < segs.size(); i++) {
          MappedSegment seg = segs.get(i);
          if (seg.verifyAbsentOrEqualRetained(key, expectedBytes, expectedCrc, dirName())) {
            if (matchedSeg == null) {
              matchedSeg = seg.name;
            }
          }
        }
        return matchedSeg;
      } finally {
        releaseAll(segs);
      }
    }

    boolean put(
        Key128 key,
        byte[] serializedBytes,
        @Nullable SegmentNamespace baseNs,
        boolean allowDedupFromBase)
        throws IOException {
      if (readOnly) {
        throw new IOException("Cannot write to read-only local analysis cache namespace " + dirName());
      }
      if (serializedBytes.length > MAX_BLOCK_RAW_BYTES) {
        throw new IOException(
            "Local analysis cache value exceeds max size (" + serializedBytes.length + " bytes)");
      }
      int crc32 = computeCrc32(serializedBytes);

      synchronized (writeLock) {
        if (closed) {
          throw new IOException("Local analysis cache namespace is closed: " + dirName());
        }
        boolean alreadyCommittedLocally = verifyAbsentOrEqual(key, serializedBytes, crc32);
        if (alreadyCommittedLocally && !pruneable) {
          if (baseNs != null) {
            baseNs.verifyAbsentOrEqual(key, serializedBytes, crc32);
          }
          return false;
        }
        StagedRecord staged = stagedIndex.get(key);
        if (staged != null) {
          verifyStagedEqualLocked(staged, serializedBytes, crc32);
          if (baseNs != null) {
            baseNs.verifyAbsentOrEqual(key, serializedBytes, crc32);
          }
          return false;
        }
        if (baseNs != null) {
          String baseSeg = baseNs.verifyAbsentOrEqualAndFindSegment(key, serializedBytes, crc32);
          if (baseSeg != null && allowDedupFromBase && !pruneable) {
            deduplicatedBaseSegments.add(baseSeg);
            return false;
          }
        }
        try {
          ensureStagingOpenLocked();
          stageValueLocked(key, serializedBytes, crc32);
          // For pruneable invalidation namespaces, we still stage already-committed records so
          // flushStagedSegment() can re-publish them under gc.lock if a concurrent compactor
          // pruned the snapshot directory before publication.
          return !alreadyCommittedLocally;
        } catch (IOException e) {
          abortStagingLocked();
          throw e;
        }
      }
    }

    private void stageValueLocked(Key128 key, byte[] serializedBytes, int crc32)
        throws IOException {
      if (stagedRecords.size() >= MAX_INDEX_ENTRIES) {
        throw new IOException("Staged SKY5 entry count exceeds limit: " + MAX_INDEX_ENTRIES);
      }
      int blockIdx;
      int offsetInBlock;
      if (serializedBytes.length == 0) {
        blockIdx = EMPTY_VALUE_BLOCK_IDX;
        offsetInBlock = 0;
        crc32 = 0;
      } else if (serializedBytes.length > BLOCK_TARGET_BYTES) {
        if (rawBlockLen > 0) {
          flushCurrentRawBlockLocked();
        }
        blockIdx = stagedBlocks.size();
        offsetInBlock = 0;
        writeBlockLocked(serializedBytes, serializedBytes.length);
      } else {
        if (rawBlockLen + serializedBytes.length > BLOCK_TARGET_BYTES) {
          flushCurrentRawBlockLocked();
        }
        blockIdx = stagedBlocks.size();
        offsetInBlock = rawBlockLen;
        System.arraycopy(serializedBytes, 0, rawBlockBuf, rawBlockLen, serializedBytes.length);
        rawBlockLen += serializedBytes.length;
      }
      StagedRecord rec =
          new StagedRecord(key, blockIdx, offsetInBlock, serializedBytes.length, crc32);
      stagedRecords.add(rec);
      stagedIndex.put(key, rec);
    }

    private void flushCurrentRawBlockLocked() throws IOException {
      if (rawBlockLen == 0) {
        return;
      }
      writeBlockLocked(rawBlockBuf, rawBlockLen);
      rawBlockLen = 0;
    }

    private void writeBlockLocked(byte[] src, int rawLen) throws IOException {
      if (stagedBlocks.size() >= MAX_BLOCK_COUNT) {
        throw new IOException("Staged SKY5 block count exceeds limit: " + MAX_BLOCK_COUNT);
      }
      int rawCrc = computeCrc32(src, 0, rawLen);
      long fileOffset = stagingFileSize;
      int flags = BLOCK_FLAG_RAW;
      byte[] toWrite = src;
      int storedLen = rawLen;

      if (rawLen >= 64) {
        try {
          long maxDstLong = Zstd.compressBound(rawLen);
          if (maxDstLong <= MAX_BLOCK_RAW_BYTES) {
            byte[] compressed = new byte[(int) maxDstLong];
            long compRes =
                Zstd.compressByteArray(
                    compressed, 0, compressed.length, src, 0, rawLen, ZSTD_COMPRESSION_LEVEL);
            if (!Zstd.isError(compRes) && compRes > 0 && compRes < (long) rawLen * 9 / 10) {
              flags = BLOCK_FLAG_ZSTD;
              toWrite = compressed;
              storedLen = (int) compRes;
            }
          }
        } catch (ZstdException ignored) {
          // Fall back cleanly to uncompressed raw block.
        }
      }

      writeFully(stagingChannel, ByteBuffer.wrap(toWrite, 0, storedLen), fileOffset);
      stagingFileSize += storedLen;
      stagedBlocks.add(new BlockMeta(fileOffset, storedLen, rawLen, rawCrc, flags));
    }

    private byte[] readAndVerifyStagedBlockLocked(int blockIdx) throws IOException {
      BlockMeta bm = stagedBlocks.get(blockIdx);
      byte[] stored = new byte[bm.storedLen()];
      readFully(stagingChannel, ByteBuffer.wrap(stored), bm.fileOffset());
      byte[] rawBlock =
          bm.flags() == BLOCK_FLAG_RAW
              ? stored
              : zstdDecompressChecked(stored, bm.rawLen(), "staged#" + blockIdx);
      if (computeCrc32(rawBlock) != bm.rawCrc32()) {
        throw new IOException("Corrupt staged SKY5 block " + blockIdx + " in " + dirName());
      }
      return rawBlock;
    }

    private byte[] readStagedValueLocked(StagedRecord staged) throws IOException {
      if (staged.blockIdx == EMPTY_VALUE_BLOCK_IDX) {
        return EMPTY_BYTES;
      }
      byte[] actual = new byte[staged.valLen];
      if (staged.blockIdx == stagedBlocks.size()) {
        System.arraycopy(rawBlockBuf, staged.offsetInBlock, actual, 0, staged.valLen);
      } else {
        byte[] rawBlock = readAndVerifyStagedBlockLocked(staged.blockIdx);
        System.arraycopy(rawBlock, staged.offsetInBlock, actual, 0, staged.valLen);
      }
      if (computeCrc32(actual) != staged.valCrc32) {
        throw new IOException("Corrupt staged SKY5 value in " + dirName());
      }
      return actual;
    }

    private void verifyStagedEqualLocked(
        StagedRecord staged, byte[] expectedBytes, int expectedCrc) throws IOException {
      if (staged.valLen != expectedBytes.length || staged.valCrc32 != expectedCrc) {
        throw new IOException("Immutable local analysis cache staged conflict in " + dirName());
      }
      byte[] actual = readStagedValueLocked(staged);
      if (!Arrays.equals(actual, expectedBytes)) {
        throw new IOException(
            "Immutable local analysis cache staged payload conflict in " + dirName());
      }
    }

    private void ensureStagingOpenLocked() throws IOException {
      if (closed) {
        throw new IOException("Local analysis cache namespace is closed: " + dirName());
      }
      if (readOnly || tmpDir == null) {
        throw new IOException("Cannot open staging segment on read-only namespace " + dirName());
      }
      if (stagingChannel != null) {
        return;
      }
      if (expectedRoot != null) {
        validateWritablePathNoCreate(dir, expectedRoot, forbiddenBase);
        ensureWritableContainedDirectory(tmpDir, expectedRoot, forbiddenBase);
      } else {
        Files.createDirectories(tmpDir);
      }
      stagingPath = tmpDir.resolve("seg-" + UUID.randomUUID() + ".pack.tmp");
      stagingChannel =
          FileChannel.open(
              stagingPath,
              StandardOpenOption.CREATE_NEW,
              StandardOpenOption.READ,
              StandardOpenOption.WRITE);
      if (rawBlockBuf == null) {
        rawBlockBuf = new byte[BLOCK_TARGET_BYTES];
      }
      rawBlockLen = 0;
      stagingFileSize = 0;
      stagedBlocks.clear();
      stagedRecords.clear();
      stagedIndex.clear();
    }

    /**
     * Refreshes committed segments under {@code writeLock}, verifies all staged block/value CRCs
     * (decompressing each staged block at most once), verifies no staged key conflicts with any
     * committed local or refreshed base segment, verifies deduplicated base segments remain
     * present, validates the staged packfile before rename, and atomically publishes it.
     */
    void flushStagedSegment(@Nullable SegmentNamespace baseNs) throws IOException {
      synchronized (writeLock) {
        if (closed) {
          abortStagingLocked();
          throw new IOException("Local analysis cache namespace is closed: " + dirName());
        }
        try {
          if (!deduplicatedBaseSegments.isEmpty()) {
            Set<String> liveBaseSegs =
                baseNs != null ? new HashSet<>(baseNs.getLoadedSegmentNamesSorted()) : Set.of();
            for (String reqBaseSeg : deduplicatedBaseSegments) {
              if (!liveBaseSegs.contains(reqBaseSeg)) {
                throw new IOException(
                    "Base segment used for deduplication vanished before flush: " + reqBaseSeg);
              }
            }
          }
          if (stagingChannel == null || stagedRecords.isEmpty()) {
            // Re-establish durability of existing namespace directory entries even when all writes
            // were deduplicated locally, so a prior failed publication dir sync cannot be bypassed
            // by a subsequent deduplicating upload before manifest publication.
            syncNamespaceDurabilityChainLocked(/* requireDirExists= */ !pruneable);
            return;
          }
          refreshLocked();

          // Single-pass block-by-block validation + conflict verification under gc.lock +
          // writeLock. stagedRecords are appended in monotonic blockIdx order (aside from -1).
          boolean allAlreadyCommittedLocally = true;
          int cachedBlockIdx = -2;
          byte[] cachedRawBlock = null;
          for (StagedRecord rec : stagedRecords) {
            byte[] stagedBytes;
            if (rec.blockIdx == EMPTY_VALUE_BLOCK_IDX) {
              stagedBytes = EMPTY_BYTES;
            } else if (rec.blockIdx == stagedBlocks.size()) {
              if (rec.offsetInBlock < 0 || rec.offsetInBlock + rec.valLen > rawBlockLen) {
                throw new IOException("Corrupt in-memory staged SKY5 bounds in " + dirName());
              }
              stagedBytes = new byte[rec.valLen];
              System.arraycopy(rawBlockBuf, rec.offsetInBlock, stagedBytes, 0, rec.valLen);
            } else {
              if (rec.blockIdx != cachedBlockIdx) {
                cachedRawBlock = readAndVerifyStagedBlockLocked(rec.blockIdx);
                cachedBlockIdx = rec.blockIdx;
              }
              if (rec.offsetInBlock < 0 || rec.offsetInBlock + rec.valLen > cachedRawBlock.length) {
                throw new IOException("Corrupt staged SKY5 block slice in " + dirName());
              }
              stagedBytes = new byte[rec.valLen];
              System.arraycopy(cachedRawBlock, rec.offsetInBlock, stagedBytes, 0, rec.valLen);
            }
            if (computeCrc32(stagedBytes) != rec.valCrc32) {
              throw new IOException("Corrupt staged SKY5 value CRC32 in " + dirName());
            }
            boolean inLocal = verifyAbsentOrEqual(rec.key, stagedBytes, rec.valCrc32);
            if (!inLocal) {
              allAlreadyCommittedLocally = false;
            }
            if (baseNs != null) {
              baseNs.verifyAbsentOrEqual(rec.key, stagedBytes, rec.valCrc32);
            }
          }

          if (allAlreadyCommittedLocally) {
            // Every staged record is verified present on disk while holding gc.lock; still sync
            // the namespace directory and its parent chain so any earlier failed publication sync
            // is durably completed before a dependent manifest can be linked.
            syncNamespaceDurabilityChainLocked(/* requireDirExists= */ true);
            return;
          }

          MappedSegment published = finalizeAndPublishStagedLocked();
          List<MappedSegment> next = new ArrayList<>(loadedSegments.size() + 1);
          next.addAll(loadedSegments);
          next.add(published);
          loadedSegments = ImmutableList.copyOf(next);
        } finally {
          abortStagingLocked();
        }
      }
    }

    /**
     * Durably synchronizes {@code dir} and its parent directory chain up to {@code expectedRoot},
     * using throwing {@link Files#readAttributes} lookups so transient attribute I/O errors fail
     * closed rather than silently bypassing required fsync barriers. Only an explicitly absent
     * optional empty namespace ({@link NoSuchFileException} with {@code !requireDirExists} and no
     * loaded segments) is skipped.
     */
    private void syncNamespaceDurabilityChainLocked(boolean requireDirExists) throws IOException {
      try {
        BasicFileAttributes dirAttrs = directoryAttributeReader.read(dir);
        if (dirAttrs.isSymbolicLink() || !dirAttrs.isDirectory()) {
          throw new IOException("Local analysis cache namespace path is not a directory: " + dir);
        }
      } catch (NoSuchFileException missing) {
        if (requireDirExists || !loadedSegments.isEmpty()) {
          throw missing;
        }
        return;
      }
      syncDirectoryRequired(dir);
      Path cur = dir.getParent();
      while (cur != null && expectedRoot != null && cur.startsWith(expectedRoot)) {
        BasicFileAttributes parentAttrs = directoryAttributeReader.read(cur);
        if (parentAttrs.isSymbolicLink() || !parentAttrs.isDirectory()) {
          throw new IOException("Local analysis cache parent path is not a directory: " + cur);
        }
        syncDirectoryRequired(cur);
        if (cur.equals(expectedRoot)) {
          break;
        }
        cur = cur.getParent();
      }
    }

    private MappedSegment finalizeAndPublishStagedLocked() throws IOException {
      flushCurrentRawBlockLocked();
      int blockCount = stagedBlocks.size();
      int entryCount = stagedRecords.size();
      if (blockCount > MAX_BLOCK_COUNT) {
        throw new IOException("Staged SKY5 block count exceeds limit: " + blockCount);
      }
      if (entryCount > MAX_INDEX_ENTRIES) {
        throw new IOException("Staged SKY5 entry count exceeds limit: " + entryCount);
      }

      stagedRecords.sort(Comparator.comparing(r -> r.key));

      int[] prefixCounts = new int[PREFIX_DIR_ENTRIES];
      for (StagedRecord r : stagedRecords) {
        prefixCounts[r.key.topByte() + 1]++;
      }
      for (int i = 1; i < PREFIX_DIR_ENTRIES; i++) {
        prefixCounts[i] += prefixCounts[i - 1];
      }

      long blockTableOffset = stagingFileSize;
      int blockTableBytes = blockCount * BLOCK_ENTRY_BYTES;
      int indexBytes = entryCount * INDEX_ENTRY_BYTES;
      byte[] metaAndFooter = new byte[blockTableBytes + PREFIX_DIR_BYTES + indexBytes + FOOTER_BYTES];
      ByteBuffer buf = ByteBuffer.wrap(metaAndFooter).order(ByteOrder.BIG_ENDIAN);

      for (BlockMeta bm : stagedBlocks) {
        buf.putLong(bm.fileOffset());
        buf.putInt(bm.storedLen());
        buf.putInt(bm.rawLen());
        buf.putInt(bm.rawCrc32());
        buf.putInt(bm.flags());
      }
      for (int i = 0; i < PREFIX_DIR_ENTRIES; i++) {
        buf.putInt(prefixCounts[i]);
      }
      for (StagedRecord rec : stagedRecords) {
        buf.putLong(rec.key.hi);
        buf.putLong(rec.key.lo);
        buf.putInt(rec.blockIdx);
        buf.putInt(rec.offsetInBlock);
        buf.putInt(rec.valLen | (rec.key.native16 ? 0 : KEY_HASHED_FLAG));
        buf.putInt(rec.valCrc32);
      }

      int metaLen = blockTableBytes + PREFIX_DIR_BYTES + indexBytes;
      int metaCrc32 = computeCrc32(metaAndFooter, 0, metaLen);
      int footerStart = metaLen;
      buf.putLong(blockTableOffset);
      buf.putInt(blockCount);
      buf.putInt(entryCount);
      buf.putInt(metaCrc32);
      buf.putInt(0);
      buf.putInt(SEGMENT_MAGIC);
      int footerCrc32 = computeCrc32(metaAndFooter, footerStart, 28);
      buf.putInt(footerCrc32);
      buf.flip();

      writeFully(stagingChannel, buf, blockTableOffset);
      stagingChannel.force(/* metaData= */ true);
      stagingChannel.close();
      stagingChannel = null;

      // Validate staged packfile BEFORE atomic rename so a malformed pack can never enter dir.
      try (MappedSegment verified = MappedSegment.open(stagingPath, blockCache)) {
        // Validation probe only.
      }

      String finalName = "seg-" + UUID.randomUUID() + ".pack";
      Path finalPath = dir.resolve(finalName);
      if (expectedRoot != null) {
        ensureWritableContainedDirectory(tmpDir, expectedRoot, forbiddenBase);
        ensureWritableContainedDirectory(dir, expectedRoot, forbiddenBase);
      } else {
        boolean existed = Files.exists(dir, LinkOption.NOFOLLOW_LINKS);
        Files.createDirectories(dir);
        if (!existed && dir.getParent() != null) {
          syncDirectoryRequired(dir.getParent());
        }
      }
      Files.move(stagingPath, finalPath, StandardCopyOption.ATOMIC_MOVE);
      stagingPath = null;
      syncNamespaceDurabilityChainLocked(/* requireDirExists= */ true);

      return MappedSegment.open(finalPath, blockCache);
    }

    /**
     * K-way merges all currently loaded segments into a single sorted, zstd-compressed {@code SKY5}
     * packfile using O(K) RAM via {@link StreamingCompactionWriter}. Installs the replacement
     * mapping before best-effort deletion of superseded files so failure during unlink never leaks
     * the replacement Arena or leaves stale in-memory membership.
     *
     * @return {@code true} if segments were compacted, {@code false} if skipped (<2 segments or
     *     merged output exceeds single-pack limits).
     */
    boolean compactToSingleSegment() throws IOException {
      synchronized (writeLock) {
        if (closed) {
          throw new IOException("Local analysis cache namespace is closed: " + dirName());
        }
        if (readOnly || tmpDir == null) {
          throw new IOException("Cannot compact read-only namespace " + dirName());
        }
        if (stagingChannel != null || !stagedRecords.isEmpty()) {
          throw new IOException("Cannot compact namespace while staging is active in " + dirName());
        }
        refreshLocked();
        ImmutableList<MappedSegment> oldSegs = loadedSegments;
        if (oldSegs.size() < 2) {
          return false;
        }

        List<MappedSegment> retained = new ArrayList<>(oldSegs.size());
        MappedSegment compacted = null;
        boolean installed = false;
        try {
          for (MappedSegment seg : oldSegs) {
            if (!seg.tryRetain()) {
              throw new IOException("Segment closed concurrently during compaction: " + seg.name);
            }
            retained.add(seg);
          }

          PriorityQueue<SegCursor> pq =
              new PriorityQueue<>(
                  Comparator.comparing((SegCursor c) -> c.currentKey)
                      .thenComparingInt(c -> c.segOrder));
          for (int i = 0; i < retained.size(); i++) {
            MappedSegment seg = retained.get(i);
            if (seg.entryCount > 0) {
              pq.add(new SegCursor(seg, i, 0, seg.readKeyAtRetained(0)));
            }
          }

          try (StreamingCompactionWriter writer =
              new StreamingCompactionWriter(dir, tmpDir, expectedRoot, forbiddenBase, blockCache)) {
            while (!pq.isEmpty()) {
              SegCursor first = pq.poll();
              Key128 key = first.currentKey;
              LookupHit hit = first.seg.readHitAtRetained(first.entryIdx);
              byte[] payload = first.seg.readPayloadRetained(hit);
              advanceCursor(pq, first);

              while (!pq.isEmpty() && pq.peek().currentKey.equals(key)) {
                SegCursor dup = pq.poll();
                LookupHit dupHit = dup.seg.readHitAtRetained(dup.entryIdx);
                if (dupHit.valLen() != hit.valLen() || dupHit.valCrc32() != hit.valCrc32()) {
                  throw new IOException("Compaction aborted: conflicting record in " + dirName());
                }
                byte[] dupPayload = dup.seg.readPayloadRetained(dupHit);
                if (!Arrays.equals(payload, dupPayload)) {
                  throw new IOException("Compaction aborted: conflicting payload in " + dirName());
                }
                advanceCursor(pq, dup);
              }
              writer.appendSortedEntry(key, payload, hit.valCrc32());
            }
            compacted = writer.finishAndPublish();
          } catch (PackLimitExceededException limitHit) {
            // Merged union exceeds single-pack capacity; keep existing valid segments intact and
            // allow manifest/invalidation retention to proceed cleanly.
            return false;
          }

          // Install replacement BEFORE deleting superseded files so an unlink error cannot leak
          // compacted's Arena or leave stale membership. Note: writer.finishAndPublish() has
          // already verified all replacement blocks/values and called syncDirectoryRequired(dir).
          ImmutableList<MappedSegment> prevLoaded = loadedSegments;
          loadedSegments = ImmutableList.of(compacted);
          installed = true;

          for (MappedSegment old : retained) {
            try {
              Files.deleteIfExists(old.path);
            } catch (IOException ignored) {
              // Best-effort cleanup; replacement is already durable and identical keys coexist.
            }
          }
          syncDirectoryBestEffort(dir);
          for (MappedSegment old : prevLoaded) {
            old.close();
          }
          return true;
        } finally {
          if (compacted != null && !installed) {
            compacted.close();
          }
          for (MappedSegment seg : retained) {
            seg.release();
          }
        }
      }
    }

    private static void advanceCursor(PriorityQueue<SegCursor> pq, SegCursor cur) {
      int nextIdx = cur.entryIdx + 1;
      if (nextIdx < cur.seg.entryCount) {
        pq.add(new SegCursor(cur.seg, cur.segOrder, nextIdx, cur.seg.readKeyAtRetained(nextIdx)));
      }
    }

    private record SegCursor(MappedSegment seg, int segOrder, int entryIdx, Key128 currentKey) {}

    void abortStaging() {
      synchronized (writeLock) {
        abortStagingLocked();
      }
    }

    private void abortStagingLocked() {
      if (stagingChannel != null) {
        try {
          stagingChannel.close();
        } catch (IOException ignored) {
        }
        stagingChannel = null;
      }
      if (stagingPath != null) {
        try {
          Files.deleteIfExists(stagingPath);
        } catch (IOException ignored) {
        }
        stagingPath = null;
      }
      stagingFileSize = 0;
      rawBlockBuf = null;
      rawBlockLen = 0;
      stagedBlocks = new ArrayList<>();
      stagedRecords = new ArrayList<>();
      stagedIndex = new HashMap<>();
      deduplicatedBaseSegments = new HashSet<>();
    }

    @Override
    public void close() {
      synchronized (writeLock) {
        closed = true;
        abortStagingLocked();
        ImmutableList<MappedSegment> segs = loadedSegments;
        loadedSegments = ImmutableList.of();
        for (MappedSegment seg : segs) {
          seg.close();
        }
      }
    }

    static void readFully(FileChannel ch, ByteBuffer dst, long position) throws IOException {
      long pos = position;
      int zeroProgress = 0;
      while (dst.hasRemaining()) {
        int n = ch.read(dst, pos);
        if (n < 0) {
          throw new IOException("Unexpected EOF reading local analysis cache at offset " + pos);
        }
        if (n == 0) {
          if (++zeroProgress >= MAX_ZERO_PROGRESS_ATTEMPTS) {
            throw new IOException("Zero-progress read on local analysis cache at offset " + pos);
          }
          Thread.yield();
          continue;
        }
        zeroProgress = 0;
        pos += n;
      }
    }

    static void writeFully(FileChannel ch, ByteBuffer src, long position) throws IOException {
      long pos = position;
      int zeroProgress = 0;
      while (src.hasRemaining()) {
        int n = ch.write(src, pos);
        if (n <= 0) {
          if (++zeroProgress >= MAX_ZERO_PROGRESS_ATTEMPTS) {
            throw new IOException("Zero-progress write on local analysis cache at offset " + pos);
          }
          Thread.yield();
          continue;
        }
        zeroProgress = 0;
        pos += n;
      }
    }
  }
}
