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

import com.google.common.collect.ImmutableList;
import com.google.common.hash.Hashing;
import com.google.common.util.concurrent.ListenableFuture;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.KeyBytesProvider;
import com.google.devtools.build.lib.skyframe.serialization.WriteStatus;
import java.io.Closeable;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.ClosedChannelException;
import java.nio.channels.FileChannel;
import java.nio.file.DirectoryIteratorException;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;
import java.util.zip.CRC32;
import javax.annotation.Nullable;

/**
 * Format-v4 indexed segment-pack persistent {@link FingerprintValueStore}.
 *
 * <p>Replaces one-file-per-chunk storage with immutable, CRC32-verified, append-only segment
 * packfiles:
 *
 * <ul>
 *   <li>{@code v4/chunks/seg-<uuid>.pack} — shared content-addressed chunks and root entries.
 *   <li>{@code v4/inv/<snapshotDigest>/seg-<uuid>.pack} — snapshot-namespaced invalidation DAG
 *       records.
 *   <li>{@code v4/metadata/} — checksummed immutable baseline manifests.
 *   <li>{@code v4/tmp/} — same-filesystem staging area for atomic segment publication.
 * </ul>
 *
 * <p>Each {@code .pack} file consists of sequential payload records followed by a 48-byte per-entry
 * trailing index and a 20-byte footer ({@code [indexOffset(8) | entryCount(4) | indexCrc32(4) |
 * MAGIC(4)]}). Staging is transaction-isolated: uncommitted writes live only in the active staging
 * map and are discarded by {@link #abortAllStaging()} if a command aborts or fails post-build
 * verification. Readers only observe committed immutable segments, with sticky byte-level conflict
 * detection and transparent channel reopen on {@link ClosedChannelException}.
 */
public final class LocalDiskFingerprintValueStore implements FingerprintValueStore, Closeable {

  static final String FORMAT_VERSION_DIR = "v4";

  private static final int SEGMENT_MAGIC = 0x534B5934; // "SKY4"
  private static final int FOOTER_BYTES = 20; // indexOffset(8) + entryCount(4) + indexCrc32(4) + magic(4)
  private static final int INDEX_ENTRY_BYTES = 48; // 32-byte sha256 + 8-byte offset + 4-byte len + 4-byte crc32
  private static final int WRITE_BUFFER_BYTES = 4 * 1024 * 1024; // 4 MiB lazily allocated on write
  private static final int MAX_INDEX_BYTES = 64 * 1024 * 1024; // 64 MiB (~1.39M entries per segment)
  private static final int MAX_VALUE_BYTES = 256 * 1024 * 1024; // 256 MiB per value
  private static final int MAX_ZERO_PROGRESS_ATTEMPTS = 8;

  private final Path storeRoot;
  private final Path tmpDir;
  private final SegmentNamespace chunksNamespace;
  private final Path invBaseDir;
  private final ConcurrentHashMap<String, SegmentNamespace> invNamespaces =
      new ConcurrentHashMap<>();
  private final AtomicBoolean closed = new AtomicBoolean(false);

  private final AtomicLong valueBytesReceived = new AtomicLong();
  private final AtomicLong valueBytesSent = new AtomicLong();
  private final AtomicLong keyBytesSent = new AtomicLong();
  private final AtomicLong entriesWritten = new AtomicLong();
  private final AtomicLong entriesFound = new AtomicLong();
  private final AtomicLong entriesNotFound = new AtomicLong();
  private final AtomicLong getBatches = new AtomicLong();
  private final AtomicLong setBatches = new AtomicLong();

  public LocalDiskFingerprintValueStore(Path cacheDir) throws IOException {
    this.storeRoot = cacheDir.resolve(FORMAT_VERSION_DIR);
    Path chunksDir = storeRoot.resolve("chunks");
    this.invBaseDir = storeRoot.resolve("inv");
    this.tmpDir = storeRoot.resolve("tmp");
    Files.createDirectories(chunksDir);
    Files.createDirectories(invBaseDir);
    Files.createDirectories(tmpDir);
    this.chunksNamespace = new SegmentNamespace(chunksDir, tmpDir);
    this.chunksNamespace.refresh();
  }

  Path getV2Root() {
    return storeRoot;
  }

  /** Refreshes newly published immutable segments in the shared {@code chunks} namespace. */
  void refreshChunks() throws IOException {
    ensureOpen();
    chunksNamespace.refresh();
  }

  /**
   * Discards all uncommitted staged entries, staging buffers, and temporary files across chunks and
   * all opened invalidation namespaces. Called on command reset/abort so rejected uploads never
   * become visible or persist into later flushes.
   */
  void abortAllStaging() {
    chunksNamespace.abortStaging();
    for (SegmentNamespace ns : invNamespaces.values()) {
      ns.abortStaging();
    }
  }

  /**
   * Atomically seals and publishes all staged segment packfiles (chunks + opened invalidation
   * scopes) onto disk and promotes their records into the live committed index. Must be called only
   * after post-build consistency verification succeeds, before publishing the baseline manifest.
   */
  void flushAllSegments() throws IOException {
    ensureOpen();
    chunksNamespace.flushStagedSegment();
    for (SegmentNamespace ns : invNamespaces.values()) {
      ns.flushStagedSegment();
    }
  }

  @Override
  public void close() {
    if (!closed.compareAndSet(false, true)) {
      return;
    }
    chunksNamespace.close();
    for (SegmentNamespace ns : invNamespaces.values()) {
      ns.close();
    }
    invNamespaces.clear();
  }

  // Note: FingerprintValueStore#shutdown() is invoked per-command by BuildTool for stats/cleanup,
  // whereas this store persists across commands on a long-lived Bazel server. Leave shutdown() as a
  // no-op and release channels explicitly via close() on directory switch or blazeShutdown().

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
    return putIntoNamespace(chunksNamespace, fingerprint.toBytes(), serializedBytes);
  }

  @Override
  public ListenableFuture<byte[]> get(KeyBytesProvider fingerprint) throws IOException {
    ensureOpen();
    byte[] bytes = readFromNamespace(chunksNamespace, fingerprint.toBytes());
    if (bytes == null) {
      return immediateFailedFuture(new MissingFingerprintValueException(fingerprint));
    }
    return immediateFuture(bytes);
  }

  /** Reads raw root-entry bytes from {@code chunks}, or returns {@code null} if absent. */
  @Nullable
  public byte[] getRawBytesOrNull(byte[] rawKey) throws IOException {
    ensureOpen();
    return readFromNamespace(chunksNamespace, rawKey);
  }

  /**
   * Returns a snapshot-scoped {@link FingerprintValueStore} backed by {@code
   * v4/inv/<snapshotDigest>/}. Only this specific namespace is refreshed on open.
   */
  public FingerprintValueStore scopedInvalidationStore(
      String snapshotDigest, boolean returnNullOnMissing) throws IOException {
    ensureOpen();
    SegmentNamespace ns = getOrOpenInvNamespace(snapshotDigest);
    ns.refresh();
    return new FingerprintValueStore() {
      @Override
      public WriteStatus put(KeyBytesProvider fingerprint, byte[] serializedBytes) {
        return putIntoNamespace(ns, fingerprint.toBytes(), serializedBytes);
      }

      @Override
      public ListenableFuture<byte[]> get(KeyBytesProvider fingerprint) throws IOException {
        ensureOpen();
        byte[] bytes = readFromNamespace(ns, fingerprint.toBytes());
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
    SegmentNamespace ns = invNamespaces.get(snapshotDigest);
    return ns != null && ns.hasAllocatedWriteBuffer();
  }

  int openSegmentHandleCountForTesting() {
    int total = chunksNamespace.openSegmentHandleCount();
    for (SegmentNamespace ns : invNamespaces.values()) {
      total += ns.openSegmentHandleCount();
    }
    return total;
  }

  void closeFirstChunkChannelForTesting() throws IOException {
    chunksNamespace.closeFirstChannelForTesting();
  }

  private void ensureOpen() throws IOException {
    if (closed.get()) {
      throw new IOException("LocalDiskFingerprintValueStore is closed");
    }
  }

  private SegmentNamespace getOrOpenInvNamespace(String snapshotDigest) throws IOException {
    SegmentNamespace existing = invNamespaces.get(snapshotDigest);
    if (existing != null) {
      return existing;
    }
    Path scopeDir = invBaseDir.resolve(snapshotDigest);
    Files.createDirectories(scopeDir);
    SegmentNamespace created = new SegmentNamespace(scopeDir, tmpDir);
    SegmentNamespace prev = invNamespaces.putIfAbsent(snapshotDigest, created);
    return prev != null ? prev : created;
  }

  private WriteStatus putIntoNamespace(
      SegmentNamespace ns, byte[] keyBytes, byte[] serializedBytes) {
    if (closed.get()) {
      return immediateFailedWriteStatus(new IOException("LocalDiskFingerprintValueStore is closed"));
    }
    HashKey key = HashKey.of(keyBytes);
    try {
      boolean wasNovel = ns.put(key, serializedBytes);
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
  private byte[] readFromNamespace(SegmentNamespace ns, byte[] rawKey) throws IOException {
    getBatches.incrementAndGet();
    byte[] bytes = ns.getOrNull(HashKey.of(rawKey));
    if (bytes == null) {
      entriesNotFound.incrementAndGet();
      return null;
    }
    valueBytesReceived.addAndGet(bytes.length);
    entriesFound.incrementAndGet();
    return bytes;
  }

  private static int computeCrc32(byte[] data, int offset, int length) {
    CRC32 crc = new CRC32();
    crc.update(data, offset, length);
    return (int) crc.getValue();
  }

  private static int computeCrc32(byte[] data) {
    return computeCrc32(data, 0, data.length);
  }

  /** 32-byte SHA-256 key wrapper with fast equality and hashCode. */
  private static final class HashKey {
    final byte[] bytes;
    private final int hashCode;

    private HashKey(byte[] bytes) {
      this.bytes = bytes;
      this.hashCode =
          ((bytes[0] & 0xFF) << 24)
              | ((bytes[1] & 0xFF) << 16)
              | ((bytes[2] & 0xFF) << 8)
              | (bytes[3] & 0xFF);
    }

    static HashKey of(byte[] rawKey) {
      return new HashKey(Hashing.sha256().hashBytes(rawKey).asBytes());
    }

    static HashKey fromDigestBytes(byte[] sha256Bytes) {
      return new HashKey(sha256Bytes);
    }

    @Override
    public int hashCode() {
      return hashCode;
    }

    @Override
    public boolean equals(Object o) {
      return (o instanceof HashKey other) && Arrays.equals(this.bytes, other.bytes);
    }
  }

  /**
   * Reopenable read-only handle for a published immutable {@code seg-*.pack} file. If an
   * interrupted thread closes the shared {@link FileChannel} via {@code InterruptibleChannel}
   * semantics, subsequent readers transparently reopen it unless the store itself has been closed.
   */
  private static final class SegmentHandle implements Closeable {
    private final Path path;
    private final AtomicReference<FileChannel> channelRef;
    private volatile boolean closed;

    SegmentHandle(Path path, FileChannel initialChannel) {
      this.path = path;
      this.channelRef = new AtomicReference<>(initialChannel);
    }

    byte[] readPayload(long offset, int length) throws IOException {
      byte[] out = new byte[length];
      for (int attempt = 0; attempt < 2; attempt++) {
        if (closed) {
          throw new IOException("Segment handle closed for " + path);
        }
        FileChannel ch = getOrReopenChannel();
        try {
          ByteBuffer dst = ByteBuffer.wrap(out);
          SegmentNamespace.readFully(ch, dst, offset);
          return out;
        } catch (ClosedChannelException e) {
          if (closed || attempt == 1) {
            throw e;
          }
          channelRef.compareAndSet(ch, null);
        }
      }
      throw new IOException("Unreachable");
    }

    private FileChannel getOrReopenChannel() throws IOException {
      FileChannel ch = channelRef.get();
      if (ch != null && ch.isOpen()) {
        return ch;
      }
      synchronized (this) {
        if (closed) {
          throw new IOException("Segment handle closed for " + path);
        }
        ch = channelRef.get();
        if (ch != null && ch.isOpen()) {
          return ch;
        }
        FileChannel reopened = FileChannel.open(path, StandardOpenOption.READ);
        channelRef.set(reopened);
        return reopened;
      }
    }

    void closeUnderlyingChannelOnlyForTesting() throws IOException {
      FileChannel ch = channelRef.get();
      if (ch != null) {
        ch.close();
      }
    }

    @Override
    public synchronized void close() {
      closed = true;
      FileChannel ch = channelRef.getAndSet(null);
      if (ch != null) {
        try {
          ch.close();
        } catch (IOException ignored) {
        }
      }
    }
  }

  private static final class EntryLoc {
    static final EntryLoc CONFLICTED = new EntryLoc(null, -1L, -1, 0, true);

    @Nullable final SegmentHandle handle;
    final long payloadOffset;
    final int valLen;
    final int crc32;
    final boolean conflicted;

    EntryLoc(
        @Nullable SegmentHandle handle,
        long payloadOffset,
        int valLen,
        int crc32,
        boolean conflicted) {
      this.handle = handle;
      this.payloadOffset = payloadOffset;
      this.valLen = valLen;
      this.crc32 = crc32;
      this.conflicted = conflicted;
    }
  }

  private static final class StagedRecord {
    final HashKey key;
    final long payloadOffset;
    final int valLen;
    final int crc32;

    StagedRecord(HashKey key, long payloadOffset, int valLen, int crc32) {
      this.key = key;
      this.payloadOffset = payloadOffset;
      this.valLen = valLen;
      this.crc32 = crc32;
    }
  }

  private static final class ParsedIndexEntry {
    final HashKey key;
    final long payloadOffset;
    final int valLen;
    final int crc32;

    ParsedIndexEntry(HashKey key, long payloadOffset, int valLen, int crc32) {
      this.key = key;
      this.payloadOffset = payloadOffset;
      this.valLen = valLen;
      this.crc32 = crc32;
    }
  }

  /**
   * Manages immutable published {@code seg-*.pack} files plus one transaction-isolated buffered
   * staging packfile for a single namespace directory ({@code v4/chunks} or {@code
   * v4/inv/<snapshotDigest>}).
   */
  private static final class SegmentNamespace implements Closeable {
    private final Path dir;
    private final Path tmpDir;
    // Committed immutable entries only; never contains uncommitted staged entries!
    private final ConcurrentHashMap<HashKey, EntryLoc> committedIndex = new ConcurrentHashMap<>();
    private final Set<String> loadedSegmentNames = ConcurrentHashMap.newKeySet();
    private final List<SegmentHandle> openHandles = new ArrayList<>();
    private final Object writeLock = new Object();

    // Transaction-isolated staging state (protected by writeLock; never visible to getOrNull).
    @Nullable private Path stagingPath;
    @Nullable private FileChannel stagingChannel;
    private long stagingFileSize = 0;
    private long stagingFlushedSize = 0;
    @Nullable private byte[] writeBuf;
    private int writeBufLen = 0;
    private final List<StagedRecord> stagedRecords = new ArrayList<>();
    private final ConcurrentHashMap<HashKey, StagedRecord> stagedIndex = new ConcurrentHashMap<>();

    SegmentNamespace(Path dir, Path tmpDir) {
      this.dir = dir;
      this.tmpDir = tmpDir;
    }

    boolean hasAllocatedWriteBuffer() {
      synchronized (writeLock) {
        return writeBuf != null;
      }
    }

    int openSegmentHandleCount() {
      synchronized (writeLock) {
        return openHandles.size();
      }
    }

    void closeFirstChannelForTesting() throws IOException {
      synchronized (writeLock) {
        if (!openHandles.isEmpty()) {
          openHandles.get(0).closeUnderlyingChannelOnlyForTesting();
        }
      }
    }

    /** Discovers and indexes any newly published immutable {@code seg-*.pack} files. */
    void refresh() throws IOException {
      if (!Files.isDirectory(dir)) {
        return;
      }
      List<Path> newSegs = new ArrayList<>();
      try (DirectoryStream<Path> stream = Files.newDirectoryStream(dir, "seg-*.pack")) {
        for (Path p : stream) {
          String name = p.getFileName().toString();
          if (!loadedSegmentNames.contains(name)) {
            newSegs.add(p);
          }
        }
      } catch (DirectoryIteratorException e) {
        throw e.getCause();
      }
      newSegs.sort(Path::compareTo);
      for (Path segPath : newSegs) {
        loadImmutableSegment(segPath);
      }
    }

    private void loadImmutableSegment(Path segPath) throws IOException {
      String name = segPath.getFileName().toString();
      if (loadedSegmentNames.contains(name)) {
        return;
      }
      FileChannel ch = FileChannel.open(segPath, StandardOpenOption.READ);
      SegmentHandle handle = new SegmentHandle(segPath, ch);
      boolean retained = false;
      try {
        long size = ch.size();
        if (size < FOOTER_BYTES) {
          throw new IOException(
              "Truncated local analysis cache segment (" + size + " bytes) in " + segPath);
        }
        ByteBuffer footer = ByteBuffer.allocate(FOOTER_BYTES);
        readFully(ch, footer, size - FOOTER_BYTES);
        footer.flip();
        long indexOffset = footer.getLong();
        int entryCount = footer.getInt();
        int expectedIndexCrc32 = footer.getInt();
        int magic = footer.getInt();
        long indexBytesLong = (long) entryCount * INDEX_ENTRY_BYTES;
        if (magic != SEGMENT_MAGIC
            || indexOffset < 0
            || entryCount < 0
            || indexBytesLong > MAX_INDEX_BYTES
            || indexOffset > size - FOOTER_BYTES
            || indexBytesLong != (size - FOOTER_BYTES - indexOffset)) {
          throw new IOException("Corrupt local analysis cache segment footer in " + segPath);
        }
        if (entryCount == 0) {
          synchronized (writeLock) {
            loadedSegmentNames.add(name);
          }
          return;
        }
        byte[] indexBytes = new byte[(int) indexBytesLong];
        readFully(ch, ByteBuffer.wrap(indexBytes), indexOffset);
        if (computeCrc32(indexBytes) != expectedIndexCrc32) {
          throw new IOException("Corrupt local analysis cache segment index CRC32 in " + segPath);
        }

        // Phase 1: Validate every descriptor before publishing any entry to committedIndex.
        ByteBuffer idxBuf = ByteBuffer.wrap(indexBytes);
        List<ParsedIndexEntry> parsed = new ArrayList<>(entryCount);
        for (int i = 0; i < entryCount; i++) {
          byte[] digest = new byte[32];
          idxBuf.get(digest);
          long payloadOffset = idxBuf.getLong();
          int valLen = idxBuf.getInt();
          int crc32 = idxBuf.getInt();
          if (payloadOffset < 0
              || valLen < 0
              || valLen > MAX_VALUE_BYTES
              || payloadOffset > indexOffset
              || valLen > indexOffset - payloadOffset) {
            throw new IOException(
                "Corrupt local analysis cache segment index entry "
                    + i
                    + " (offset="
                    + payloadOffset
                    + ", len="
                    + valLen
                    + ", indexOffset="
                    + indexOffset
                    + ") in "
                    + segPath);
          }
          parsed.add(new ParsedIndexEntry(HashKey.fromDigestBytes(digest), payloadOffset, valLen, crc32));
        }

        // Phase 2: Merge into committedIndex under writeLock with unified sticky conflict policy.
        synchronized (writeLock) {
          if (loadedSegmentNames.contains(name)) {
            return;
          }
          // Track handle before merging so any partial merge before an I/O error never leaves
          // committedIndex pointing at a closed handle; only mark segment loaded once complete.
          openHandles.add(handle);
          retained = true;
          int insertedOrKept = 0;
          for (ParsedIndexEntry entry : parsed) {
            EntryLoc incoming =
                new EntryLoc(handle, entry.payloadOffset, entry.valLen, entry.crc32, false);
            EntryLoc result = mergeCommittedEntryLocked(entry.key, incoming);
            if (result == incoming) {
              insertedOrKept++;
            }
          }
          loadedSegmentNames.add(name);
          if (insertedOrKept == 0) {
            openHandles.remove(openHandles.size() - 1);
            retained = false;
          }
        }
      } finally {
        if (!retained) {
          handle.close();
        }
      }
    }

    /**
     * Merges {@code incoming} into {@link #committedIndex} under {@link #writeLock}. Conflicts are
     * sticky and verified by actual payload byte equality when length and CRC32 match.
     */
    private EntryLoc mergeCommittedEntryLocked(HashKey key, EntryLoc incoming) throws IOException {
      EntryLoc existing = committedIndex.get(key);
      if (existing == null) {
        committedIndex.put(key, incoming);
        return incoming;
      }
      if (existing.conflicted) {
        return existing;
      }
      if (existing.valLen != incoming.valLen || existing.crc32 != incoming.crc32) {
        committedIndex.put(key, EntryLoc.CONFLICTED);
        return EntryLoc.CONFLICTED;
      }
      byte[] existingBytes = existing.handle.readPayload(existing.payloadOffset, existing.valLen);
      byte[] incomingBytes = incoming.handle.readPayload(incoming.payloadOffset, incoming.valLen);
      if (!Arrays.equals(existingBytes, incomingBytes)) {
        committedIndex.put(key, EntryLoc.CONFLICTED);
        return EntryLoc.CONFLICTED;
      }
      return existing;
    }

    boolean put(HashKey key, byte[] serializedBytes) throws IOException {
      if (serializedBytes.length > MAX_VALUE_BYTES) {
        throw new IOException(
            "Local analysis cache value exceeds max size (" + serializedBytes.length + " bytes)");
      }
      int crc32 = computeCrc32(serializedBytes);
      EntryLoc committed = committedIndex.get(key);
      if (committed != null) {
        verifyCommittedEqual(key, committed, serializedBytes, crc32);
        return false;
      }

      synchronized (writeLock) {
        committed = committedIndex.get(key);
        if (committed != null) {
          verifyCommittedEqual(key, committed, serializedBytes, crc32);
          return false;
        }
        StagedRecord staged = stagedIndex.get(key);
        if (staged != null) {
          verifyStagedEqualLocked(staged, serializedBytes, crc32);
          return false;
        }
        try {
          ensureStagingOpenLocked();
          long payloadOffset = stagingFileSize;
          appendToWriteBufferLocked(serializedBytes);
          stagingFileSize += serializedBytes.length;

          StagedRecord rec = new StagedRecord(key, payloadOffset, serializedBytes.length, crc32);
          stagedRecords.add(rec);
          stagedIndex.put(key, rec);
          return true;
        } catch (IOException e) {
          abortStagingLocked();
          throw e;
        }
      }
    }

    private void verifyCommittedEqual(
        HashKey key, EntryLoc existing, byte[] expectedBytes, int expectedCrc) throws IOException {
      if (existing.conflicted
          || existing.valLen != expectedBytes.length
          || existing.crc32 != expectedCrc) {
        committedIndex.put(key, EntryLoc.CONFLICTED);
        throw new IOException("Immutable local analysis cache record conflict in " + dir.getFileName());
      }
      byte[] actual = existing.handle.readPayload(existing.payloadOffset, existing.valLen);
      if (!Arrays.equals(actual, expectedBytes)) {
        committedIndex.put(key, EntryLoc.CONFLICTED);
        throw new IOException(
            "Immutable local analysis cache payload conflict in " + dir.getFileName());
      }
    }

    private void verifyStagedEqualLocked(
        StagedRecord staged, byte[] expectedBytes, int expectedCrc) throws IOException {
      if (staged.valLen != expectedBytes.length || staged.crc32 != expectedCrc) {
        throw new IOException("Immutable local analysis cache staged conflict in " + dir.getFileName());
      }
      if (staged.payloadOffset + staged.valLen > stagingFlushedSize) {
        flushWriteBufferLocked();
      }
      byte[] actual = new byte[staged.valLen];
      readFully(stagingChannel, ByteBuffer.wrap(actual), staged.payloadOffset);
      if (!Arrays.equals(actual, expectedBytes)) {
        throw new IOException(
            "Immutable local analysis cache staged payload conflict in " + dir.getFileName());
      }
    }

    @Nullable
    byte[] getOrNull(HashKey key) throws IOException {
      EntryLoc loc = committedIndex.get(key);
      if (loc == null) {
        return null;
      }
      if (loc.conflicted) {
        throw new IOException(
            "Conflicting immutable local analysis cache record in " + dir.getFileName());
      }
      byte[] data = loc.handle.readPayload(loc.payloadOffset, loc.valLen);
      if (computeCrc32(data) != loc.crc32) {
        throw new IOException(
            "CRC32 mismatch reading local analysis cache record in " + dir.getFileName());
      }
      return data;
    }

    private void ensureStagingOpenLocked() throws IOException {
      if (stagingChannel != null) {
        return;
      }
      Files.createDirectories(tmpDir);
      stagingPath = tmpDir.resolve("seg-" + UUID.randomUUID() + ".pack.tmp");
      stagingChannel =
          FileChannel.open(
              stagingPath,
              StandardOpenOption.CREATE_NEW,
              StandardOpenOption.READ,
              StandardOpenOption.WRITE);
      if (writeBuf == null) {
        writeBuf = new byte[WRITE_BUFFER_BYTES];
      }
      writeBufLen = 0;
      stagingFileSize = 0;
      stagingFlushedSize = 0;
      stagedRecords.clear();
      stagedIndex.clear();
    }

    private void appendToWriteBufferLocked(byte[] data) throws IOException {
      if (data.length > writeBuf.length) {
        flushWriteBufferLocked();
        writeFully(stagingChannel, ByteBuffer.wrap(data), stagingFlushedSize);
        stagingFlushedSize += data.length;
        return;
      }
      if (writeBuf.length - writeBufLen < data.length) {
        flushWriteBufferLocked();
      }
      System.arraycopy(data, 0, writeBuf, writeBufLen, data.length);
      writeBufLen += data.length;
    }

    private void flushWriteBufferLocked() throws IOException {
      if (writeBufLen == 0 || stagingChannel == null || writeBuf == null) {
        return;
      }
      writeFully(stagingChannel, ByteBuffer.wrap(writeBuf, 0, writeBufLen), stagingFlushedSize);
      stagingFlushedSize += writeBufLen;
      writeBufLen = 0;
    }

    void flushStagedSegment() throws IOException {
      synchronized (writeLock) {
        if (stagingChannel == null || stagedRecords.isEmpty()) {
          abortStagingLocked();
          return;
        }
        SegmentHandle publishedHandle = null;
        boolean retained = false;
        try {
          flushWriteBufferLocked();
          long indexOffset = stagingFlushedSize;
          int count = stagedRecords.size();
          long indexBytesLong = (long) count * INDEX_ENTRY_BYTES;
          if (indexBytesLong > MAX_INDEX_BYTES) {
            throw new IOException(
                "Staged local analysis cache segment index exceeds max size ("
                    + indexBytesLong
                    + " bytes)");
          }
          byte[] idxAndFooterBytes = new byte[(int) indexBytesLong + FOOTER_BYTES];
          ByteBuffer idxAndFooter = ByteBuffer.wrap(idxAndFooterBytes);
          for (StagedRecord rec : stagedRecords) {
            idxAndFooter.put(rec.key.bytes);
            idxAndFooter.putLong(rec.payloadOffset);
            idxAndFooter.putInt(rec.valLen);
            idxAndFooter.putInt(rec.crc32);
          }
          int indexCrc32 = computeCrc32(idxAndFooterBytes, 0, (int) indexBytesLong);
          idxAndFooter.putLong(indexOffset);
          idxAndFooter.putInt(count);
          idxAndFooter.putInt(indexCrc32);
          idxAndFooter.putInt(SEGMENT_MAGIC);
          idxAndFooter.flip();
          writeFully(stagingChannel, idxAndFooter, indexOffset);
          stagingChannel.force(/* metaData= */ true);
          stagingChannel.close();
          stagingChannel = null;

          String finalName = "seg-" + UUID.randomUUID() + ".pack";
          Path finalPath = dir.resolve(finalName);
          Files.createDirectories(dir);
          Files.move(stagingPath, finalPath, StandardCopyOption.ATOMIC_MOVE);
          stagingPath = null;

          FileChannel roChannel = FileChannel.open(finalPath, StandardOpenOption.READ);
          publishedHandle = new SegmentHandle(finalPath, roChannel);
          loadedSegmentNames.add(finalName);

          int inserted = 0;
          for (StagedRecord rec : stagedRecords) {
            EntryLoc incoming =
                new EntryLoc(publishedHandle, rec.payloadOffset, rec.valLen, rec.crc32, false);
            EntryLoc merged = mergeCommittedEntryLocked(rec.key, incoming);
            if (merged == incoming) {
              inserted++;
            }
          }
          if (inserted > 0) {
            openHandles.add(publishedHandle);
            retained = true;
          }
        } finally {
          if (publishedHandle != null && !retained) {
            publishedHandle.close();
          }
          abortStagingLocked();
        }
      }
    }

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
      stagingFlushedSize = 0;
      writeBuf = null;
      writeBufLen = 0;
      stagedRecords.clear();
      stagedIndex.clear();
    }

    @Override
    public void close() {
      synchronized (writeLock) {
        abortStagingLocked();
        for (SegmentHandle handle : openHandles) {
          handle.close();
        }
        openHandles.clear();
        committedIndex.clear();
        loadedSegmentNames.clear();
      }
    }

    private static void readFully(FileChannel ch, ByteBuffer dst, long offset) throws IOException {
      long pos = offset;
      int zeroProgress = 0;
      while (dst.hasRemaining()) {
        int n = ch.read(dst, pos);
        if (n < 0) {
          throw new IOException(
              "Unexpected EOF reading local analysis cache segment at offset " + pos);
        }
        if (n == 0) {
          if (++zeroProgress >= MAX_ZERO_PROGRESS_ATTEMPTS) {
            throw new IOException(
                "Zero-progress read on local analysis cache segment at offset " + pos);
          }
          continue;
        }
        zeroProgress = 0;
        pos += n;
      }
    }

    private static void writeFully(FileChannel ch, ByteBuffer src, long offset) throws IOException {
      long pos = offset;
      int zeroProgress = 0;
      while (src.hasRemaining()) {
        int n = ch.write(src, pos);
        if (n <= 0) {
          if (++zeroProgress >= MAX_ZERO_PROGRESS_ATTEMPTS) {
            throw new IOException(
                "Zero-progress write on local analysis cache segment at offset " + pos);
          }
          continue;
        }
        zeroProgress = 0;
        pos += n;
      }
    }
  }
}
