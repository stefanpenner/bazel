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
package com.google.devtools.build.lib.remote.disk;

import static java.nio.charset.StandardCharsets.UTF_8;

import com.google.common.flogger.GoogleLogger;
import java.io.Closeable;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.ClosedChannelException;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.file.AtomicMoveNotSupportedException;
import java.nio.file.Files;
import java.nio.file.NoSuchFileException;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.time.Duration;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.UUID;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.LongAdder;
import java.util.concurrent.locks.ReentrantLock;
import java.util.zip.CRC32;
import javax.annotation.Nullable;

/**
 * Multi-process-safe, append-only packed ActionCache store that collapses tens of thousands of
 * loose {@code ac/<xx>/<hash>} files into 4 files ({@code ac.head}, {@code ac.lock}, {@code
 * ac-<gen>.dat}, {@code ac-<gen>.idx}).
 *
 * <p>Concurrency model:
 *
 * <ul>
 *   <li>Writers and compactors acquire a JVM-local {@link ReentrantLock} (keyed by canonical
 *       directory) followed by a cross-process exclusive {@link FileLock} on {@code ac.lock}.
 *   <li>Normal appends write the complete checksummed record to {@code ac-<gen>.dat} first, then
 *       append the 96-byte checksummed entry to {@code ac-<gen>.idx}.
 *   <li>Readers are lock-free across processes: they check {@code ac.head} for generation changes,
 *       incrementally tail {@code ac-<gen>.idx}, and issue a single positioned {@code pread}
 *       against {@code ac-<gen>.dat} with full CRC32 verification.
 *   <li>Compaction writes {@code ac-<gen+1>.dat} + {@code ac-<gen+1>.idx}, fsyncs both, atomically
 *       swaps {@code ac.head}, and unlinks the superseded generation files.
 * </ul>
 */
final class PackedActionCache implements Closeable {

  private static final GoogleLogger logger = GoogleLogger.forEnclosingClass();

  static final String PACK_DIR_NAME = "ac_pack";

  private static final int HEAD_MAGIC = 0x41435032; // "ACP2" (128B page-aligned idx)
  private static final int HEAD_BYTES = 16;

  private static final int REC_MAGIC = 0x41435031; // "ACP1"
  private static final int REC_HEADER_BYTES = 24;

  static final int MAX_KEY_BYTES = 64;
  private static final int IDX_ENTRY_BYTES = 128; // Divides 4096-byte OS page evenly (4096 % 128 == 0)
  private static final int MAX_VALUE_BYTES = 64 * 1024 * 1024;

  private static final long DEFAULT_TOUCH_INTERVAL_MS = Duration.ofHours(1).toMillis();

  private static final ConcurrentHashMap<Path, ReentrantLock> JVM_LOCKS = new ConcurrentHashMap<>();

  record IndexEntry(long dataOffset, int valLen, long mtimeMs) {}

  record CompactionStats(long totalEntries, long deletedEntries, long deletedBytes) {}

  record StatsSnapshot(
      long currentGen,
      int indexEntries,
      long hits,
      long misses,
      long puts,
      long putIfAbsentWrites,
      long putIfAbsentSkips,
      long touches,
      long genReloads,
      long crcRejects,
      long tornTailTruncations,
      long openRaceRetries,
      long retryExhaustions,
      long touchErrors,
      long getNanosTotal,
      long getNanosMax,
      long putNanosTotal,
      long putNanosMax,
      long lockWaitNanosTotal,
      long lockWaitNanosMax) {}

  private final Path dir;
  private final Path headPath;
  private final Path lockPath;
  private final ReentrantLock jvmLock;
  private final long touchIntervalMs;

  // Golden-4 observability counters (latency, traffic, errors, saturation).
  private final LongAdder hits = new LongAdder();
  private final LongAdder misses = new LongAdder();
  private final LongAdder puts = new LongAdder();
  private final LongAdder putIfAbsentWrites = new LongAdder();
  private final LongAdder putIfAbsentSkips = new LongAdder();
  private final LongAdder touches = new LongAdder();
  private final LongAdder genReloads = new LongAdder();
  private final LongAdder crcRejects = new LongAdder();
  private final LongAdder tornTailTruncations = new LongAdder();
  private final LongAdder openRaceRetries = new LongAdder();
  private final LongAdder retryExhaustions = new LongAdder();
  private final LongAdder touchErrors = new LongAdder();
  private final LongAdder getNanosTotal = new LongAdder();
  private final AtomicLong getNanosMax = new AtomicLong();
  private final LongAdder putNanosTotal = new LongAdder();
  private final AtomicLong putNanosMax = new AtomicLong();
  private final LongAdder lockWaitNanosTotal = new LongAdder();
  private final AtomicLong lockWaitNanosMax = new AtomicLong();

  // Synchronizes reader channel reopening and incremental index catch-up within this instance.
  private final Object readerMonitor = new Object();
  private final ConcurrentHashMap<String, IndexEntry> index = new ConcurrentHashMap<>();
  private long currentGen = -1;
  private long indexedBytes = 0;
  @Nullable private FileChannel datReadChannel;
  @Nullable private FileChannel idxReadChannel;
  private volatile boolean closed = false;

  PackedActionCache(Path dir) throws IOException {
    this(dir, DEFAULT_TOUCH_INTERVAL_MS);
  }

  PackedActionCache(Path dir, long touchIntervalMs) throws IOException {
    Files.createDirectories(dir);
    this.dir = dir.toRealPath();
    this.headPath = this.dir.resolve("ac.head");
    this.lockPath = this.dir.resolve("ac.lock");
    this.jvmLock = JVM_LOCKS.computeIfAbsent(this.dir, k -> new ReentrantLock());
    this.touchIntervalMs = touchIntervalMs;
  }

  static boolean supportsKey(String hash) {
    return !hash.isEmpty() && hash.getBytes(UTF_8).length <= MAX_KEY_BYTES;
  }

  @Nullable
  byte[] get(String hash) throws IOException {
    if (!supportsKey(hash) || closed) {
      return null;
    }
    long t0 = System.nanoTime();
    try {
      for (int attempt = 0; attempt < 4; attempt++) {
        FileChannel datCh;
        long gen = -1;
        IndexEntry entry;
        try {
          synchronized (readerMonitor) {
            if (closed) {
              return null;
            }
            ensureReaderUpToDateLocked();
            if (datReadChannel == null || currentGen <= 0) {
              misses.increment();
              return null;
            }
            gen = currentGen;
            entry = index.get(hash);
            if (entry == null) {
              misses.increment();
              return null;
            }
            datCh = datReadChannel;
          }

          byte[] val = readAndVerifyRecord(datCh, hash, entry.dataOffset(), entry.valLen());
          if (val != null) {
            hits.increment();
            long nowMs = System.currentTimeMillis();
            if (touchIntervalMs >= 0 && nowMs - entry.mtimeMs() >= touchIntervalMs) {
              tryTouch(hash, gen, entry, nowMs);
            }
            return val;
          }
          crcRejects.increment();
        } catch (ClosedChannelException | NoSuchFileException e) {
          // Concurrent compaction unlinked the generation mid-open or mid-read; reload and retry.
          openRaceRetries.increment();
        }
        if (gen > 0) {
          invalidateReader(gen);
        }
      }
      retryExhaustions.increment();
      misses.increment();
      return null;
    } finally {
      long elapsed = System.nanoTime() - t0;
      getNanosTotal.add(elapsed);
      recordMax(getNanosMax, elapsed);
    }
  }

  void put(String hash, byte[] value) throws IOException {
    putInternal(hash, value, /* onlyIfAbsent= */ false);
  }

  /**
   * Stores {@code value} for {@code hash} only if {@code hash} does not currently exist in the
   * active generation. Used for legacy {@code ac/} promotion so stale reads never overwrite newer
   * uploads.
   */
  boolean putIfAbsent(String hash, byte[] value) throws IOException {
    return putInternal(hash, value, /* onlyIfAbsent= */ true);
  }

  private boolean putInternal(String hash, byte[] value, boolean onlyIfAbsent) throws IOException {
    byte[] keyBytes = hash.getBytes(UTF_8);
    if (keyBytes.length == 0 || keyBytes.length > MAX_KEY_BYTES || value.length > MAX_VALUE_BYTES) {
      throw new IllegalArgumentException(
          "Unsupported packed AC entry size: keyLen=" + keyBytes.length + ", valLen=" + value.length);
    }
    long t0 = System.nanoTime();
    long nowMs = System.currentTimeMillis();
    jvmLock.lock();
    try (FileChannel lockCh = openLockChannel();
        FileLock ignored = lockCh.lock()) {
      long lockWait = System.nanoTime() - t0;
      lockWaitNanosTotal.add(lockWait);
      recordMax(lockWaitNanosMax, lockWait);

      long gen = readHeadGeneration();
      if (gen <= 0) {
        gen = maxExistingGeneration(dir) + 1;
        createEmptyGeneration(gen);
        writeHeadAtomic(gen);
        sweepOrphanGenerations(dir, gen);
      }

      Path datPath = datPath(gen);
      Path idxPath = idxPath(gen);
      if (onlyIfAbsent && hasKeyInGeneration(gen, idxPath, hash)) {
        putIfAbsentSkips.increment();
        return false;
      }

      long dataOffset;
      try (FileChannel datCh =
          FileChannel.open(
              datPath, StandardOpenOption.CREATE, StandardOpenOption.WRITE, StandardOpenOption.APPEND)) {
        dataOffset = datCh.size();
        ByteBuffer recBuf = encodeRecord(keyBytes, value, nowMs);
        writeFully(datCh, recBuf);
      }
      if (appendAlignedIndexEntry(
          idxPath, encodeIndexEntry(keyBytes, dataOffset, value.length, nowMs))) {
        tornTailTruncations.increment();
      }

      synchronized (readerMonitor) {
        if (currentGen == gen) {
          index.put(hash, new IndexEntry(dataOffset, value.length, nowMs));
        }
      }
      if (onlyIfAbsent) {
        putIfAbsentWrites.increment();
      } else {
        puts.increment();
      }
      return true;
    } finally {
      jvmLock.unlock();
      long elapsed = System.nanoTime() - t0;
      putNanosTotal.add(elapsed);
      recordMax(putNanosMax, elapsed);
    }
  }

  private boolean hasKeyInGeneration(long gen, Path idxPath, String hash) throws IOException {
    synchronized (readerMonitor) {
      if (currentGen == gen && idxReadChannel != null) {
        long idxSize = idxReadChannel.size();
        if (idxSize >= indexedBytes + IDX_ENTRY_BYTES) {
          indexedBytes = readIndexFrom(idxReadChannel, indexedBytes, index);
        }
        return index.containsKey(hash);
      }
    }
    if (!Files.exists(idxPath)) {
      return false;
    }
    Map<String, IndexEntry> diskMap = new HashMap<>();
    try (FileChannel idxCh = FileChannel.open(idxPath, StandardOpenOption.READ)) {
      readIndexFrom(idxCh, 0, diskMap);
    }
    return diskMap.containsKey(hash);
  }

  void tryTouch(String hash, long expectedGen, IndexEntry entry, long nowMs) {
    if (!jvmLock.tryLock()) {
      return;
    }
    try (FileChannel lockCh = openLockChannel();
        FileLock lock = lockCh.tryLock()) {
      if (lock == null) {
        return;
      }
      if (readHeadGeneration() != expectedGen) {
        return;
      }
      // Recheck the latest on-disk offset under ac.lock so a stale read never rolls back a newer put.
      synchronized (readerMonitor) {
        if (currentGen != expectedGen || idxReadChannel == null) {
          return;
        }
        long idxSize = idxReadChannel.size();
        if (idxSize >= indexedBytes + IDX_ENTRY_BYTES) {
          indexedBytes = readIndexFrom(idxReadChannel, indexedBytes, index);
        }
        IndexEntry latest = index.get(hash);
        if (latest == null || latest.dataOffset() != entry.dataOffset()) {
          return;
        }
      }
      byte[] keyBytes = hash.getBytes(UTF_8);
      if (appendAlignedIndexEntry(
          idxPath(expectedGen),
          encodeIndexEntry(keyBytes, entry.dataOffset(), entry.valLen(), nowMs))) {
        tornTailTruncations.increment();
      }
      touches.increment();
      synchronized (readerMonitor) {
        if (currentGen == expectedGen) {
          IndexEntry cur = index.get(hash);
          if (cur != null && cur.dataOffset() == entry.dataOffset()) {
            index.put(hash, new IndexEntry(entry.dataOffset(), entry.valLen(), nowMs));
          }
        }
      }
    } catch (IOException ignored) {
      // Touch is best-effort LRU refresh; never fail a cache hit because of it.
      touchErrors.increment();
    } finally {
      jvmLock.unlock();
    }
  }

  /**
   * Truncates any unaligned torn tail on {@code idxPath} before writing a page-aligned 128-byte
   * index entry so crashes during index writes can never misalign subsequent entries.
   *
   * @return {@code true} if an unaligned torn tail was truncated.
   */
  private static boolean appendAlignedIndexEntry(Path idxPath, ByteBuffer idxBuf)
      throws IOException {
    boolean truncated = false;
    try (FileChannel idxCh =
        FileChannel.open(idxPath, StandardOpenOption.CREATE, StandardOpenOption.WRITE)) {
      long size = idxCh.size();
      long alignedEnd = size - (size % IDX_ENTRY_BYTES);
      if (size != alignedEnd) {
        idxCh.truncate(alignedEnd);
        truncated = true;
      }
      idxCh.position(alignedEnd);
      writeFully(idxCh, idxBuf);
    }
    return truncated;
  }

  /**
   * Compacts {@code dir}, pruning overwritten records, entries older than {@code maxAge}, and
   * oldest entries exceeding {@code maxSizeBytes}.
   */
  static CompactionStats compactDirectory(
      Path dir, Optional<Long> maxSizeBytes, Optional<Duration> maxAge) throws IOException {
    return compactDirectory(dir, maxSizeBytes, maxAge, Long.MIN_VALUE);
  }

  /**
   * Compacts {@code dir}, pruning overwritten records, entries older than {@code maxAge} or {@code
   * minMtimeMs}, and oldest entries exceeding {@code maxSizeBytes}.
   */
  static CompactionStats compactDirectory(
      Path dir, Optional<Long> maxSizeBytes, Optional<Duration> maxAge, long minMtimeMs)
      throws IOException {
    if (!Files.isDirectory(dir)) {
      return new CompactionStats(0, 0, 0);
    }
    Path realDir = dir.toRealPath();
    ReentrantLock jvmLock = JVM_LOCKS.computeIfAbsent(realDir, k -> new ReentrantLock());
    Path headPath = realDir.resolve("ac.head");
    Path lockPath = realDir.resolve("ac.lock");

    long tCompactStart = System.nanoTime();
    jvmLock.lock();
    try (FileChannel lockCh =
            FileChannel.open(
                lockPath, StandardOpenOption.CREATE, StandardOpenOption.READ, StandardOpenOption.WRITE);
        FileLock ignored = lockCh.lock()) {
      long lockWaitNs = System.nanoTime() - tCompactStart;
      long oldGen = readHeadGeneration(headPath);
      if (oldGen <= 0) {
        return new CompactionStats(0, 0, 0);
      }
      Path oldDatPath = realDir.resolve("ac-" + oldGen + ".dat");
      Path oldIdxPath = realDir.resolve("ac-" + oldGen + ".idx");
      if (!Files.exists(oldDatPath) || !Files.exists(oldIdxPath)) {
        return new CompactionStats(0, 0, 0);
      }

      Map<String, IndexEntry> liveMap = new HashMap<>();
      try (FileChannel oldIdx = FileChannel.open(oldIdxPath, StandardOpenOption.READ)) {
        readIndexFrom(oldIdx, 0, liveMap);
      }

      long totalBefore = liveMap.size();
      long nowMs = System.currentTimeMillis();
      long ageCutoffMs = maxAge.map(d -> nowMs - d.toMillis()).orElse(Long.MIN_VALUE);
      long cutoffMs = Math.max(ageCutoffMs, minMtimeMs);

      record LiveItem(String key, IndexEntry entry, long approxBytes) {}
      List<LiveItem> survivors = new ArrayList<>(liveMap.size());
      long deletedEntries = 0;
      long deletedBytes = 0;
      long survivingBytes = 0;

      for (Map.Entry<String, IndexEntry> e : liveMap.entrySet()) {
        long recBytes = REC_HEADER_BYTES + e.getKey().getBytes(UTF_8).length + (long) e.getValue().valLen();
        if (e.getValue().mtimeMs() < cutoffMs) {
          deletedEntries++;
          deletedBytes += recBytes;
        } else {
          survivors.add(new LiveItem(e.getKey(), e.getValue(), recBytes));
          survivingBytes += recBytes;
        }
      }

      if (maxSizeBytes.isPresent() && survivingBytes > maxSizeBytes.get()) {
        survivors.sort(Comparator.comparingLong(item -> item.entry().mtimeMs()));
        int dropIdx = 0;
        long limit = maxSizeBytes.get();
        while (dropIdx < survivors.size() && survivingBytes > limit) {
          LiveItem dropped = survivors.get(dropIdx++);
          survivingBytes -= dropped.approxBytes();
          deletedEntries++;
          deletedBytes += dropped.approxBytes();
        }
        survivors = survivors.subList(dropIdx, survivors.size());
      }

      long oldDatSize = Files.size(oldDatPath);
      boolean deadSpaceHigh = oldDatSize > survivingBytes * 2 + (4L << 20);
      if (deletedEntries == 0 && !deadSpaceHigh) {
        sweepOrphanGenerations(realDir, oldGen);
        return new CompactionStats(totalBefore, 0, 0);
      }

      long newGen = Math.max(oldGen, maxExistingGeneration(realDir)) + 1;
      Path newDatPath = realDir.resolve("ac-" + newGen + ".dat");
      Path newIdxPath = realDir.resolve("ac-" + newGen + ".idx");
      Files.deleteIfExists(newDatPath);
      Files.deleteIfExists(newIdxPath);

      try (FileChannel oldDat = FileChannel.open(oldDatPath, StandardOpenOption.READ);
          FileChannel newDat =
              FileChannel.open(
                  newDatPath,
                  StandardOpenOption.CREATE_NEW,
                  StandardOpenOption.WRITE);
          FileChannel newIdx =
              FileChannel.open(
                  newIdxPath,
                  StandardOpenOption.CREATE_NEW,
                  StandardOpenOption.WRITE)) {
        long newOffset = 0;
        for (LiveItem item : survivors) {
          byte[] val =
              readAndVerifyRecord(
                  oldDat, item.key(), item.entry().dataOffset(), item.entry().valLen());
          if (val == null) {
            deletedEntries++;
            deletedBytes += item.approxBytes();
            continue;
          }
          byte[] keyBytes = item.key().getBytes(UTF_8);
          ByteBuffer recBuf = encodeRecord(keyBytes, val, item.entry().mtimeMs());
          int recLen = recBuf.remaining();
          writeFully(newDat, recBuf);
          ByteBuffer idxBuf =
              encodeIndexEntry(keyBytes, newOffset, val.length, item.entry().mtimeMs());
          writeFully(newIdx, idxBuf);
          newOffset += recLen;
        }
        newDat.force(true);
        newIdx.force(true);
      }

      writeHeadAtomic(realDir, headPath, newGen);
      long newDatSize = Files.size(newDatPath);
      sweepOrphanGenerations(realDir, newGen);
      double elapsedMs = (System.nanoTime() - tCompactStart) / 1_000_000.0;
      double lockWaitMs = lockWaitNs / 1_000_000.0;
      logger.atInfo().log(
          "PackedActionCache compact[%s]: gen=%d->%d kept=%d deleted=%d dat=%.1fMiB->%.1fMiB"
              + " lock_wait=%.2fms elapsed=%.2fms",
          realDir,
          oldGen,
          newGen,
          totalBefore - deletedEntries,
          deletedEntries,
          oldDatSize / (1024.0 * 1024.0),
          newDatSize / (1024.0 * 1024.0),
          lockWaitMs,
          elapsedMs);
      return new CompactionStats(totalBefore, deletedEntries, deletedBytes);
    } finally {
      jvmLock.unlock();
    }
  }

  private void ensureReaderUpToDateLocked() throws IOException {
    long headGen = readHeadGeneration();
    if (headGen <= 0) {
      closeReaderChannelsLocked();
      currentGen = -1;
      indexedBytes = 0;
      index.clear();
      return;
    }
    if (headGen != currentGen || datReadChannel == null || idxReadChannel == null) {
      closeReaderChannelsLocked();
      index.clear();
      indexedBytes = 0;
      Path dPath = datPath(headGen);
      Path iPath = idxPath(headGen);
      FileChannel newDat = FileChannel.open(dPath, StandardOpenOption.READ);
      FileChannel newIdx;
      try {
        newIdx = FileChannel.open(iPath, StandardOpenOption.READ);
      } catch (IOException e) {
        try {
          newDat.close();
        } catch (IOException suppressed) {
          e.addSuppressed(suppressed);
        }
        throw e;
      }
      datReadChannel = newDat;
      idxReadChannel = newIdx;
      currentGen = headGen;
      genReloads.increment();
    }
    long idxSize = idxReadChannel.size();
    if (idxSize >= indexedBytes + IDX_ENTRY_BYTES) {
      indexedBytes = readIndexFrom(idxReadChannel, indexedBytes, index);
    }
  }

  private void invalidateReader(long failedGen) {
    synchronized (readerMonitor) {
      if (currentGen != failedGen) {
        return;
      }
      closeReaderChannelsLocked();
      currentGen = -1;
      indexedBytes = 0;
      index.clear();
    }
  }

  private void closeReaderChannelsLocked() {
    if (datReadChannel != null) {
      try {
        datReadChannel.close();
      } catch (IOException ignored) {
      }
      datReadChannel = null;
    }
    if (idxReadChannel != null) {
      try {
        idxReadChannel.close();
      } catch (IOException ignored) {
      }
      idxReadChannel = null;
    }
  }

  StatsSnapshot snapshotStats() {
    long gen;
    int entries;
    synchronized (readerMonitor) {
      gen = currentGen;
      entries = index.size();
    }
    return new StatsSnapshot(
        gen,
        entries,
        hits.sum(),
        misses.sum(),
        puts.sum(),
        putIfAbsentWrites.sum(),
        putIfAbsentSkips.sum(),
        touches.sum(),
        genReloads.sum(),
        crcRejects.sum(),
        tornTailTruncations.sum(),
        openRaceRetries.sum(),
        retryExhaustions.sum(),
        touchErrors.sum(),
        getNanosTotal.sum(),
        getNanosMax.get(),
        putNanosTotal.sum(),
        putNanosMax.get(),
        lockWaitNanosTotal.sum(),
        lockWaitNanosMax.get());
  }

  private static void recordMax(AtomicLong maxField, long candidate) {
    long cur;
    do {
      cur = maxField.get();
      if (candidate <= cur) {
        return;
      }
    } while (!maxField.compareAndSet(cur, candidate));
  }

  @Override
  public void close() {
    StatsSnapshot snap = snapshotStats();
    closed = true;
    synchronized (readerMonitor) {
      closeReaderChannelsLocked();
      index.clear();
    }
    long totalOps = snap.hits() + snap.misses() + snap.puts() + snap.putIfAbsentWrites();
    if (totalOps > 0) {
      long getCount = Math.max(1L, snap.hits() + snap.misses());
      long putCount = Math.max(1L, snap.puts() + snap.putIfAbsentWrites() + snap.putIfAbsentSkips());
      String msg =
          String.format(
              "PackedActionCache[gen=%d entries=%d]: hits=%d misses=%d puts=%d"
                  + " promote_ok=%d promote_skip=%d touches=%d reloads=%d"
                  + " | get_avg=%.3fms get_max=%.3fms put_avg=%.3fms put_max=%.3fms"
                  + " lock_wait_max=%.3fms"
                  + " | crc_rej=%d torn_trunc=%d retries=%d exhausted=%d touch_err=%d",
              snap.currentGen(),
              snap.indexEntries(),
              snap.hits(),
              snap.misses(),
              snap.puts(),
              snap.putIfAbsentWrites(),
              snap.putIfAbsentSkips(),
              snap.touches(),
              snap.genReloads(),
              (snap.getNanosTotal() / (double) getCount) / 1_000_000.0,
              snap.getNanosMax() / 1_000_000.0,
              (snap.putNanosTotal() / (double) putCount) / 1_000_000.0,
              snap.putNanosMax() / 1_000_000.0,
              snap.lockWaitNanosMax() / 1_000_000.0,
              snap.crcRejects(),
              snap.tornTailTruncations(),
              snap.openRaceRetries(),
              snap.retryExhaustions(),
              snap.touchErrors());
      if (snap.crcRejects() > 0 || snap.tornTailTruncations() > 0 || snap.retryExhaustions() > 0) {
        logger.atWarning().log("%s", msg);
      } else {
        logger.atInfo().log("%s", msg);
      }
    }
  }

  private FileChannel openLockChannel() throws IOException {
    return FileChannel.open(
        lockPath, StandardOpenOption.CREATE, StandardOpenOption.READ, StandardOpenOption.WRITE);
  }

  private Path datPath(long gen) {
    return dir.resolve("ac-" + gen + ".dat");
  }

  private Path idxPath(long gen) {
    return dir.resolve("ac-" + gen + ".idx");
  }

  private void createEmptyGeneration(long gen) throws IOException {
    if (!Files.exists(datPath(gen))) {
      Files.createFile(datPath(gen));
    }
    if (!Files.exists(idxPath(gen))) {
      Files.createFile(idxPath(gen));
    }
  }

  private static long maxExistingGeneration(Path dir) throws IOException {
    long max = 0;
    try (var stream = Files.list(dir)) {
      for (Path p : (Iterable<Path>) stream::iterator) {
        long g = parseGenNumber(p.getFileName().toString());
        if (g > max) {
          max = g;
        }
      }
    }
    return max;
  }

  private static void sweepOrphanGenerations(Path dir, long activeGen) throws IOException {
    try (var stream = Files.list(dir)) {
      for (Path p : (Iterable<Path>) stream::iterator) {
        String name = p.getFileName().toString();
        long g = parseGenNumber(name);
        if ((g > 0 && g != activeGen) || name.startsWith(".ac.head.")) {
          try {
            Files.deleteIfExists(p);
          } catch (IOException ignored) {
            // Best-effort cleanup of superseded generation or crashed temp file.
          }
        }
      }
    }
  }

  private static long parseGenNumber(String fileName) {
    if (!fileName.startsWith("ac-")) {
      return -1;
    }
    int dot = fileName.lastIndexOf('.');
    if (dot <= 3) {
      return -1;
    }
    String ext = fileName.substring(dot);
    if (!ext.equals(".dat") && !ext.equals(".idx")) {
      return -1;
    }
    try {
      return Long.parseLong(fileName.substring(3, dot));
    } catch (NumberFormatException e) {
      return -1;
    }
  }

  private long readHeadGeneration() throws IOException {
    return readHeadGeneration(headPath);
  }

  private static long readHeadGeneration(Path headPath) throws IOException {
    byte[] bytes;
    try {
      bytes = Files.readAllBytes(headPath);
    } catch (NoSuchFileException e) {
      return -1;
    }
    if (bytes.length != HEAD_BYTES) {
      return -1;
    }
    ByteBuffer buf = ByteBuffer.wrap(bytes);
    int magic = buf.getInt();
    long gen = buf.getLong();
    int crc = buf.getInt();
    if (magic != HEAD_MAGIC || gen <= 0) {
      return -1;
    }
    CRC32 check = new CRC32();
    check.update(bytes, 0, 12);
    return ((int) check.getValue() == crc) ? gen : -1;
  }

  private void writeHeadAtomic(long gen) throws IOException {
    writeHeadAtomic(dir, headPath, gen);
  }

  private static void writeHeadAtomic(Path dir, Path headPath, long gen) throws IOException {
    byte[] bytes = new byte[HEAD_BYTES];
    ByteBuffer buf = ByteBuffer.wrap(bytes);
    buf.putInt(HEAD_MAGIC);
    buf.putLong(gen);
    CRC32 crc = new CRC32();
    crc.update(bytes, 0, 12);
    buf.putInt((int) crc.getValue());

    Path tmp = dir.resolve(".ac.head." + UUID.randomUUID());
    try (FileChannel ch =
        FileChannel.open(tmp, StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
      writeFully(ch, ByteBuffer.wrap(bytes));
      ch.force(true);
    }
    try {
      Files.move(tmp, headPath, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
    } catch (AtomicMoveNotSupportedException e) {
      Files.move(tmp, headPath, StandardCopyOption.REPLACE_EXISTING);
    }
  }

  private static ByteBuffer encodeRecord(byte[] keyBytes, byte[] value, long mtimeMs) {
    int total = REC_HEADER_BYTES + keyBytes.length + value.length;
    byte[] raw = new byte[total];
    ByteBuffer buf = ByteBuffer.wrap(raw);
    buf.putInt(REC_MAGIC);
    buf.putInt(keyBytes.length);
    buf.putInt(value.length);
    buf.putLong(mtimeMs);
    buf.putInt(0); // CRC placeholder
    buf.put(keyBytes);
    buf.put(value);

    CRC32 crc = new CRC32();
    crc.update(raw, 4, 16); // keyLen + valLen + mtimeMs
    crc.update(raw, REC_HEADER_BYTES, keyBytes.length + value.length);
    buf.putInt(20, (int) crc.getValue());
    buf.position(0);
    return buf;
  }

  private static ByteBuffer encodeIndexEntry(
      byte[] keyBytes, long dataOffset, int valLen, long mtimeMs) {
    byte[] raw = new byte[IDX_ENTRY_BYTES];
    ByteBuffer buf = ByteBuffer.wrap(raw);
    buf.put((byte) keyBytes.length);
    buf.put((byte) 0); // flags
    buf.putShort((short) 0); // reserved
    buf.put(keyBytes);
    buf.position(68);
    buf.putLong(dataOffset);
    buf.putInt(valLen);
    buf.putLong(mtimeMs);
    CRC32 crc = new CRC32();
    crc.update(raw, 0, 88);
    buf.putInt((int) crc.getValue());
    buf.putInt(0);
    buf.position(0);
    return buf;
  }

  private static long readIndexFrom(
      FileChannel idxCh, long startOffset, Map<String, IndexEntry> target) throws IOException {
    long size = idxCh.size();
    long alignedEnd = size - (size % IDX_ENTRY_BYTES);
    if (alignedEnd <= startOffset) {
      return startOffset;
    }
    byte[] chunk = new byte[IDX_ENTRY_BYTES * 512]; // 64 KiB (512 * 128B)
    long pos = startOffset;
    while (pos < alignedEnd) {
      int toRead = (int) Math.min(chunk.length, alignedEnd - pos);
      ByteBuffer buf = ByteBuffer.wrap(chunk, 0, toRead);
      int read = readFullyAt(idxCh, buf, pos);
      int complete = read - (read % IDX_ENTRY_BYTES);
      int advanced = 0;
      for (int off = 0; off < complete; off += IDX_ENTRY_BYTES) {
        ByteBuffer eb = ByteBuffer.wrap(chunk, off, IDX_ENTRY_BYTES).slice();
        int storedCrc = eb.getInt(88);
        CRC32 crc = new CRC32();
        crc.update(chunk, off, 88);
        if ((int) crc.getValue() != storedCrc) {
          // If this is the final entry, it may be a transient in-flight write; stop advancing
          // indexedBytes so the next read retries once the write finishes.
          if (pos + off + IDX_ENTRY_BYTES == alignedEnd) {
            return pos + advanced;
          }
          advanced = off + IDX_ENTRY_BYTES;
          continue;
        }
        int keyLen = chunk[off] & 0xFF;
        if (keyLen > 0 && keyLen <= MAX_KEY_BYTES) {
          String key = new String(chunk, off + 4, keyLen, UTF_8);
          long dataOffset = eb.getLong(68);
          int valLen = eb.getInt(76);
          long mtimeMs = eb.getLong(80);
          if (dataOffset >= 0 && valLen >= 0 && valLen <= MAX_VALUE_BYTES) {
            target.put(key, new IndexEntry(dataOffset, valLen, mtimeMs));
          }
        }
        advanced = off + IDX_ENTRY_BYTES;
      }
      if (advanced == 0) {
        break;
      }
      pos += advanced;
    }
    return pos;
  }

  @Nullable
  private static byte[] readAndVerifyRecord(
      FileChannel datCh, String expectedHash, long dataOffset, int expectedValLen)
      throws IOException {
    byte[] expectedKey = expectedHash.getBytes(UTF_8);
    int totalLen = REC_HEADER_BYTES + expectedKey.length + expectedValLen;
    if (expectedValLen < 0 || expectedValLen > MAX_VALUE_BYTES) {
      return null;
    }
    byte[] raw = new byte[totalLen];
    int read = readFullyAt(datCh, ByteBuffer.wrap(raw), dataOffset);
    if (read != totalLen) {
      return null;
    }
    ByteBuffer buf = ByteBuffer.wrap(raw);
    if (buf.getInt() != REC_MAGIC) {
      return null;
    }
    int keyLen = buf.getInt();
    int valLen = buf.getInt();
    long ignoredMtime = buf.getLong();
    int storedCrc = buf.getInt();
    if (keyLen != expectedKey.length || valLen != expectedValLen) {
      return null;
    }
    CRC32 crc = new CRC32();
    crc.update(raw, 4, 16);
    crc.update(raw, REC_HEADER_BYTES, keyLen + valLen);
    if ((int) crc.getValue() != storedCrc) {
      return null;
    }
    for (int i = 0; i < keyLen; i++) {
      if (raw[REC_HEADER_BYTES + i] != expectedKey[i]) {
        return null;
      }
    }
    byte[] val = new byte[valLen];
    System.arraycopy(raw, REC_HEADER_BYTES + keyLen, val, 0, valLen);
    return val;
  }

  private static void writeFully(FileChannel ch, ByteBuffer buf) throws IOException {
    while (buf.hasRemaining()) {
      ch.write(buf);
    }
  }

  private static int readFullyAt(FileChannel ch, ByteBuffer buf, long offset) throws IOException {
    int total = 0;
    long pos = offset;
    while (buf.hasRemaining()) {
      int n = ch.read(buf, pos);
      if (n < 0) {
        break;
      }
      total += n;
      pos += n;
    }
    return total;
  }
}
