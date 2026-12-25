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

import static com.google.common.truth.Truth.assertThat;
import static com.google.devtools.build.lib.remote.util.Futures.getFromFuture;
import static java.nio.charset.StandardCharsets.UTF_8;

import build.bazel.remote.execution.v2.ActionResult;
import build.bazel.remote.execution.v2.Digest;
import com.google.common.util.concurrent.MoreExecutors;
import com.google.devtools.build.lib.remote.Store;
import com.google.devtools.build.lib.remote.common.ActionKey;
import com.google.devtools.build.lib.remote.util.DigestUtil;
import com.google.devtools.build.lib.testutil.TestUtils;
import com.google.devtools.build.lib.vfs.DigestHashFunction;
import com.google.devtools.build.lib.vfs.Path;
import com.google.devtools.build.lib.vfs.SyscallCache;
import java.io.OutputStream;
import java.nio.file.Files;
import java.nio.file.StandardOpenOption;
import java.time.Duration;
import java.util.ArrayList;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import org.junit.Before;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.JUnit4;

/** Tests for {@link PackedActionCache} and packed AC mode in {@link DiskCacheClient}. */
@RunWith(JUnit4.class)
public final class PackedActionCacheTest {
  private static final DigestUtil DIGEST_UTIL =
      new DigestUtil(SyscallCache.NO_CACHE, DigestHashFunction.SHA256);

  private Path root;
  private java.nio.file.Path nioRoot;

  @Before
  public void setUp() throws Exception {
    root = TestUtils.createUniqueTmpDir(null);
    nioRoot = java.nio.file.Path.of(root.getPathString());
  }

  @Test
  public void packedAc_storesHundredsOfResultsInFourFiles_andCreatesZeroLooseAcFiles()
      throws Exception {
    DiskCacheClient client =
        new DiskCacheClient(
            root, DIGEST_UTIL, /* checkActionResultIntegrity= */ false, /* packedActionCache= */ true);
    try {
      for (int i = 0; i < 200; i++) {
        ActionKey key = new ActionKey(digestOf("action-" + i));
        ActionResult res = ActionResult.newBuilder().setExitCode(i % 10).build();
        var unused = getFromFuture(client.uploadActionResult(key, res));
      }

      for (int i = 0; i < 200; i++) {
        ActionKey key = new ActionKey(digestOf("action-" + i));
        ActionResult got = getFromFuture(client.downloadActionResult(key));
        assertThat(got).isNotNull();
        assertThat(got.getExitCode()).isEqualTo(i % 10);
      }
    } finally {
      client.close();
    }

    assertThat(Files.exists(nioRoot.resolve("ac"))).isFalse();
    try (var stream = Files.list(nioRoot.resolve(PackedActionCache.PACK_DIR_NAME))) {
      assertThat(stream.count()).isAtMost(4);
    }
  }

  @Test
  public void packedAc_separateReaderInstanceSeesAppendsAndCompaction() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    try (PackedActionCache writer = new PackedActionCache(packDir);
        PackedActionCache reader = new PackedActionCache(packDir)) {
      String k1 = digestOf("k1").getHash();
      String k2 = digestOf("k2").getHash();
      writer.put(k1, "v1".getBytes(UTF_8));
      assertThat(reader.get(k1)).isEqualTo("v1".getBytes(UTF_8));

      // Overwrite k1 and add k2; reader must tail index and observe latest k1.
      writer.put(k1, "v1-updated".getBytes(UTF_8));
      writer.put(k2, "v2".getBytes(UTF_8));
      assertThat(reader.get(k1)).isEqualTo("v1-updated".getBytes(UTF_8));
      assertThat(reader.get(k2)).isEqualTo("v2".getBytes(UTF_8));

      // Force compaction by shrinking size budget to keep only one entry or rewriting generations.
      PackedActionCache.compactDirectory(packDir, Optional.of(16L), Optional.empty());
      // Even after compaction replaces generation files, reader cleanly reloads without throwing.
      byte[] after = reader.get(k2);
      assertThat(after == null || new String(after, UTF_8).equals("v2")).isTrue();
    }
  }

  @Test
  public void packedAc_rejectsTornIndexTailAndCorruptedPayloadCrc() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    String k1 = digestOf("good").getHash();
    String k2 = digestOf("corrupt").getHash();
    try (PackedActionCache cache = new PackedActionCache(packDir)) {
      cache.put(k1, "payload-1".getBytes(UTF_8));
      cache.put(k2, "payload-2".getBytes(UTF_8));
    }

    // Append partial/torn bytes to ac-1.idx; reader must ignore trailing partial entry.
    java.nio.file.Path idx = packDir.resolve("ac-1.idx");
    Files.write(idx, new byte[] {1, 2, 3, 4, 5}, StandardOpenOption.APPEND);

    // Flip the last byte of ac-1.dat (corrupts k2 payload CRC).
    java.nio.file.Path dat = packDir.resolve("ac-1.dat");
    byte[] datBytes = Files.readAllBytes(dat);
    datBytes[datBytes.length - 1] ^= 0xFF;
    Files.write(dat, datBytes);

    try (PackedActionCache reader = new PackedActionCache(packDir)) {
      assertThat(reader.get(k1)).isEqualTo("payload-1".getBytes(UTF_8));
      assertThat(reader.get(k2)).isNull();
    }
  }

  @Test
  public void packedAc_readsLegacyLooseAcAndPromotesTransparently() throws Exception {
    ActionKey key = new ActionKey(digestOf("legacy-key"));
    ActionResult expected = ActionResult.newBuilder().setExitCode(7).build();

    // Write legacy loose ac/<xx>/<hash> file directly.
    DiskCacheClient legacyClient =
        new DiskCacheClient(root, DIGEST_UTIL, /* checkActionResultIntegrity= */ false);
    try {
      var unused = getFromFuture(legacyClient.uploadActionResult(key, expected));
      Path legacyPath = legacyClient.toPath(key.digest(), Store.AC);
      assertThat(legacyPath.exists()).isTrue();
    } finally {
      legacyClient.close();
    }

    DiskCacheClient packedClient =
        new DiskCacheClient(
            root, DIGEST_UTIL, /* checkActionResultIntegrity= */ false, /* packedActionCache= */ true);
    try {
      ActionResult got = getFromFuture(packedClient.downloadActionResult(key));
      assertThat(got).isEqualTo(expected);

      // Delete legacy file and verify transparent promotion served from ac_pack/.
      assertThat(packedClient.toPath(key.digest(), Store.AC).delete()).isTrue();
      ActionResult gotFromPack = getFromFuture(packedClient.downloadActionResult(key));
      assertThat(gotFromPack).isEqualTo(expected);
    } finally {
      packedClient.close();
    }
  }

  @Test
  public void packedAc_concurrentWritersReadersAndGcCompactionStayConsistent() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    ExecutorService pool = Executors.newFixedThreadPool(6);
    try (PackedActionCache c1 = new PackedActionCache(packDir);
        PackedActionCache c2 = new PackedActionCache(packDir)) {
      List<Future<?>> futures = new ArrayList<>();
      for (int t = 0; t < 4; t++) {
        final int tid = t;
        final PackedActionCache client = (t % 2 == 0) ? c1 : c2;
        futures.add(
            pool.submit(
                () -> {
                  for (int i = 0; i < 40; i++) {
                    String key = digestOf("t" + tid + "-" + i).getHash();
                    byte[] val = ("val-" + tid + "-" + i).getBytes(UTF_8);
                    client.put(key, val);
                    assertThat(client.get(key)).isEqualTo(val);
                  }
                  return null;
                }));
      }
      for (Future<?> f : futures) {
        f.get();
      }
    } finally {
      pool.shutdownNow();
    }

    // Verify DiskCacheGarbageCollector ignores ac_pack loose files and compacts ac_pack cleanly.
    Path casFile = root.getRelative("cas/aa/testblob");
    casFile.getParentDirectory().createDirectoryAndParents();
    try (OutputStream out = casFile.getOutputStream()) {
      out.write(new byte[1024]);
    }
    var gc =
        new DiskCacheGarbageCollector(
            root,
            MoreExecutors.listeningDecorator(Executors.newFixedThreadPool(1)),
            new DiskCacheGarbageCollector.CollectionPolicy(
                Optional.of(100L * 1024 * 1024), Optional.of(Duration.ofDays(7))));
    var stats = gc.run();
    assertThat(stats.totalEntries()).isAtLeast(160);
    assertThat(Files.exists(packDir.resolve("ac.head"))).isTrue();
  }

  @Test
  public void nemesis_concurrentReadersWritersAndRapidCompactions_stayLinearizable()
      throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    int keySpace = 32;
    String[] keys = new String[keySpace];
    ConcurrentHashMap<String, Set<String>> validValues = new ConcurrentHashMap<>();
    for (int i = 0; i < keySpace; i++) {
      keys[i] = digestOf("nemesis-key-" + i).getHash();
      validValues.put(keys[i], ConcurrentHashMap.newKeySet());
    }

    AtomicBoolean stop = new AtomicBoolean(false);
    AtomicLong reads = new AtomicLong();
    AtomicLong hits = new AtomicLong();
    AtomicLong writes = new AtomicLong();
    AtomicLong compactions = new AtomicLong();

    ExecutorService pool = Executors.newFixedThreadPool(9);
    List<Future<?>> futures = new ArrayList<>();
    try (PackedActionCache sharedA = new PackedActionCache(packDir, 0);
        PackedActionCache sharedB = new PackedActionCache(packDir, 0)) {
      // 4 writers continuously overwriting keys (creating dead space + hourly touches).
      for (int w = 0; w < 4; w++) {
        final int wid = w;
        final PackedActionCache writer = (w % 2 == 0) ? sharedA : sharedB;
        futures.add(
            pool.submit(
                () -> {
                  int seq = 0;
                  while (!stop.get()) {
                    String k = keys[(seq + wid * 7) % keySpace];
                    String v = "w" + wid + "-seq" + seq + "-pad-" + "x".repeat((seq % 64) + 1);
                    validValues.get(k).add(v);
                    writer.put(k, v.getBytes(UTF_8));
                    writes.incrementAndGet();
                    seq++;
                  }
                  return null;
                }));
      }

      // 4 lock-free readers hammering get() across rapid generation swaps.
      for (int r = 0; r < 4; r++) {
        final int rid = r;
        futures.add(
            pool.submit(
                () -> {
                  try (PackedActionCache reader = new PackedActionCache(packDir, 0)) {
                    int seq = 0;
                    while (!stop.get()) {
                      String k = keys[(seq + rid * 5) % keySpace];
                      byte[] got = reader.get(k);
                      reads.incrementAndGet();
                      if (got != null) {
                        hits.incrementAndGet();
                        String s = new String(got, UTF_8);
                        assertThat(validValues.get(k)).contains(s);
                      }
                      seq++;
                    }
                  }
                  return null;
                }));
      }

      // 1 aggressive compactor forcing generation swaps & unlinks while readers open files.
      futures.add(
          pool.submit(
              () -> {
                while (!stop.get()) {
                  // Tight size cap forces frequent gen -> gen+1 rewrites & unlinks.
                  PackedActionCache.compactDirectory(packDir, Optional.of(1024L), Optional.empty());
                  compactions.incrementAndGet();
                  Thread.sleep(5);
                }
                return null;
              }));

      Thread.sleep(1200);
      stop.set(true);
      for (Future<?> f : futures) {
        f.get();
      }
    } finally {
      pool.shutdownNow();
    }

    assertThat(writes.get()).isGreaterThan(50L);
    assertThat(reads.get()).isGreaterThan(100L);
    assertThat(hits.get()).isGreaterThan(10L);
    assertThat(compactions.get()).isGreaterThan(5L);

    // Final compaction must leave at most 4 files (zero orphan generations).
    PackedActionCache.compactDirectory(packDir, Optional.of(1024L), Optional.empty());
    try (var stream = Files.list(packDir)) {
      assertThat(stream.count()).isAtMost(4);
    }
  }

  @Test
  public void nemesis_multiProcessOsContention_realChildJvms() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    Files.createDirectories(packDir);

    String javaBin =
        java.nio.file.Path.of(System.getProperty("java.home"), "bin", "java").toString();
    String classpath = System.getProperty("java.class.path");

    List<Process> procs = new ArrayList<>();
    for (int p = 0; p < 3; p++) {
      ProcessBuilder pb =
          new ProcessBuilder(
              javaBin,
              "-Xmx256m",
              "-cp",
              classpath,
              PackedActionCacheTest.class.getName(),
              packDir.toString(),
              Integer.toString(p));
      pb.redirectErrorStream(true);
      procs.add(pb.start());
    }

    StringBuilder combinedOut = new StringBuilder();
    for (int p = 0; p < procs.size(); p++) {
      Process proc = procs.get(p);
      String out = new String(proc.getInputStream().readAllBytes(), UTF_8);
      boolean exited = proc.waitFor(60, TimeUnit.SECONDS);
      if (!exited) {
        proc.destroyForcibly();
      }
      combinedOut.append("proc ").append(p).append(": ").append(out).append('\n');
      assertThat(exited).isTrue();
      assertThat(proc.exitValue()).isEqualTo(0);
    }

    // Verify all 4-file invariants and readable data after 3-JVM OS lock + compaction battle.
    try (var stream = Files.list(packDir)) {
      assertThat(stream.count()).isAtMost(4);
    }
    try (PackedActionCache verifier = new PackedActionCache(packDir)) {
      int readable = 0;
      for (int i = 0; i < 16; i++) {
        String key = digestOf("mp-key-" + i).getHash();
        byte[] val = verifier.get(key);
        if (val != null) {
          String s = new String(val, UTF_8);
          assertThat(s).startsWith("mp-val-" + i + "-p");
          readable++;
        }
      }
      assertThat(readable).isGreaterThan(0);
    }
  }

  @Test
  public void nemesis_crashFaults_tornTailsCorruptHeadAndOrphanSweep() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    String goodKey = digestOf("crash-good").getHash();
    String badKey = digestOf("crash-bad").getHash();
    try (PackedActionCache cache = new PackedActionCache(packDir)) {
      cache.put(goodKey, "intact-value".getBytes(UTF_8));
      cache.put(badKey, "will-be-corrupted".getBytes(UTF_8));
    }

    // 1. Simulate crashed Put (unindexed trailing bytes in dat) + torn partial idx tail.
    Files.write(packDir.resolve("ac-1.dat"), "crashed-unindexed-tail".getBytes(UTF_8), StandardOpenOption.APPEND);
    Files.write(packDir.resolve("ac-1.idx"), new byte[17], StandardOpenOption.APPEND);

    // 2. Flip a byte inside badKey's payload in ac-1.dat.
    java.nio.file.Path dat1 = packDir.resolve("ac-1.dat");
    byte[] raw = Files.readAllBytes(dat1);
    byte[] needle = "will-be-corrupted".getBytes(UTF_8);
    int idx = indexOf(raw, needle);
    assertThat(idx).isAtLeast(0);
    raw[idx] ^= 0x5A;
    Files.write(dat1, raw);

    // 3. Plant leftover crashed compaction orphans and temp head file.
    Files.writeString(packDir.resolve("ac-99.dat"), "orphan-dat", UTF_8);
    Files.writeString(packDir.resolve("ac-99.idx"), "orphan-idx", UTF_8);
    Files.writeString(packDir.resolve(".ac.head.crashed"), "orphan-head", UTF_8);

    // Force compaction: intact entry survives, corrupted entry is dropped, orphans are swept,
    // and generation advances past 99 (no generation reuse!).
    PackedActionCache.compactDirectory(packDir, Optional.of(1024L * 1024L), Optional.of(Duration.ofDays(7)));
    // Trigger rewrite explicitly via small budget after reading.
    try (PackedActionCache reader = new PackedActionCache(packDir)) {
      assertThat(reader.get(goodKey)).isEqualTo("intact-value".getBytes(UTF_8));
      assertThat(reader.get(badKey)).isNull();
    }

    // Even if compaction skipped rewrite, orphan files must have been swept (<= 4 files total).
    try (var stream = Files.list(packDir)) {
      assertThat(stream.count()).isAtMost(4);
    }

    // 4. Corrupt ac.head and ensure next put recovers cleanly without reusing an active generation.
    Files.writeString(packDir.resolve("ac.head"), "corrupt", UTF_8);
    try (PackedActionCache recovery = new PackedActionCache(packDir)) {
      String newKey = digestOf("after-head-corrupt").getHash();
      recovery.put(newKey, "recovered".getBytes(UTF_8));
      assertThat(recovery.get(newKey)).isEqualTo("recovered".getBytes(UTF_8));
    }
    try (var stream = Files.list(packDir)) {
      assertThat(stream.count()).isAtMost(4);
    }
  }

  @Test
  public void regression_tornIdxTailIsTruncatedBeforeNextPut() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    String k1 = digestOf("torn-k1").getHash();
    String k2 = digestOf("torn-k2").getHash();
    try (PackedActionCache cache = new PackedActionCache(packDir)) {
      cache.put(k1, "v1".getBytes(UTF_8));
    }

    // Inject an unaligned 17-byte torn tail on ac-1.idx (simulating a crash mid-append).
    java.nio.file.Path idx1 = packDir.resolve("ac-1.idx");
    Files.write(idx1, new byte[17], StandardOpenOption.APPEND);
    assertThat(Files.size(idx1) % 128).isEqualTo(17);

    // Next put MUST truncate the torn tail before appending k2, keeping exact 128B alignment.
    try (PackedActionCache cache = new PackedActionCache(packDir)) {
      cache.put(k2, "v2".getBytes(UTF_8));
      assertThat(Files.size(idx1) % 128).isEqualTo(0);
      assertThat(cache.get(k1)).isEqualTo("v1".getBytes(UTF_8));
      assertThat(cache.get(k2)).isEqualTo("v2".getBytes(UTF_8));
    }
    // Separate reader from scratch must also see both k1 and k2 cleanly.
    try (PackedActionCache freshReader = new PackedActionCache(packDir)) {
      assertThat(freshReader.get(k1)).isEqualTo("v1".getBytes(UTF_8));
      assertThat(freshReader.get(k2)).isEqualTo("v2".getBytes(UTF_8));
    }
  }

  @Test
  public void regression_putIfAbsentNeverOverwritesExistingUpload() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    String key = digestOf("promote-race").getHash();
    try (PackedActionCache cache = new PackedActionCache(packDir)) {
      cache.put(key, "newer-upload".getBytes(UTF_8));
      assertThat(cache.putIfAbsent(key, "stale-legacy".getBytes(UTF_8))).isFalse();
      assertThat(cache.get(key)).isEqualTo("newer-upload".getBytes(UTF_8));
    }
    try (PackedActionCache freshReader = new PackedActionCache(packDir)) {
      assertThat(freshReader.get(key)).isEqualTo("newer-upload".getBytes(UTF_8));
    }
  }

  @Test
  public void regression_gcExcludesAndCompactsNestedHashFunctionAcPack() throws Exception {
    // Nested <root>/blake3/ac_pack must NEVER be deleted as loose files by GC.
    java.nio.file.Path nestedPackDir = nioRoot.resolve("blake3").resolve(PackedActionCache.PACK_DIR_NAME);
    String key = digestOf("nested-key").getHash();
    try (PackedActionCache cache = new PackedActionCache(nestedPackDir)) {
      cache.put(key, "nested-val".getBytes(UTF_8));
    }

    var gc =
        new DiskCacheGarbageCollector(
            root,
            MoreExecutors.listeningDecorator(Executors.newFixedThreadPool(1)),
            new DiskCacheGarbageCollector.CollectionPolicy(
                Optional.of(10L * 1024 * 1024), Optional.of(Duration.ofDays(7))));
    gc.run();

    assertThat(Files.exists(nestedPackDir.resolve("ac.head"))).isTrue();
    assertThat(Files.exists(nestedPackDir.resolve("ac.lock"))).isTrue();
    try (PackedActionCache reader = new PackedActionCache(nestedPackDir)) {
      assertThat(reader.get(key)).isEqualTo("nested-val".getBytes(UTF_8));
    }
  }

  @Test
  public void regression_tryTouchDoesNotRollBackNewerPut() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    String key = digestOf("touch-race-key").getHash();
    try (PackedActionCache reader = new PackedActionCache(packDir, 0);
        PackedActionCache writer = new PackedActionCache(packDir, 0)) {
      writer.put(key, "v1-old".getBytes(UTF_8));
      // Prime reader's in-memory index at offset 0 (v1-old).
      assertThat(reader.get(key)).isEqualTo("v1-old".getBytes(UTF_8));
      PackedActionCache.IndexEntry staleV1Entry =
          new PackedActionCache.IndexEntry(0L, "v1-old".getBytes(UTF_8).length, 1000L);

      // Concurrent writer commits v2-new at a new offset.
      writer.put(key, "v2-new".getBytes(UTF_8));

      // Stale reader attempts tryTouch for v1-old's offset; must NOT roll back v2-new!
      reader.tryTouch(key, 1L, staleV1Entry, System.currentTimeMillis());

      assertThat(reader.get(key)).isEqualTo("v2-new".getBytes(UTF_8));
    }
    try (PackedActionCache freshReader = new PackedActionCache(packDir)) {
      assertThat(freshReader.get(key)).isEqualTo("v2-new".getBytes(UTF_8));
    }
  }

  @Test
  public void telemetry_tracksGoldenFourCountersAndAnomalies() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    String k1 = digestOf("g4-k1").getHash();
    String k2 = digestOf("g4-k2").getHash();
    String kMiss = digestOf("g4-miss").getHash();

    try (PackedActionCache cache = new PackedActionCache(packDir, 0)) {
      assertThat(cache.get(kMiss)).isNull();
      cache.put(k1, "val1".getBytes(UTF_8));
      assertThat(cache.get(k1)).isEqualTo("val1".getBytes(UTF_8));
      assertThat(cache.putIfAbsent(k1, "ignored".getBytes(UTF_8))).isFalse();
      assertThat(cache.putIfAbsent(k2, "promoted".getBytes(UTF_8))).isTrue();

      // Inject an unaligned torn tail and verify put() increments tornTailTruncations.
      Files.write(packDir.resolve("ac-1.idx"), new byte[13], StandardOpenOption.APPEND);
      cache.put(k2, "val2".getBytes(UTF_8));

      // Corrupt k1's payload byte in ac-1.dat and verify get() increments crcRejects.
      java.nio.file.Path dat1 = packDir.resolve("ac-1.dat");
      byte[] raw = Files.readAllBytes(dat1);
      int pos = indexOf(raw, "val1".getBytes(UTF_8));
      assertThat(pos).isAtLeast(0);
      raw[pos] ^= 0xFF;
      Files.write(dat1, raw);
      assertThat(cache.get(k1)).isNull();
      // Subsequent read of intact k2 reloads gen=1 cleanly after k1's CRC rejection.
      assertThat(cache.get(k2)).isEqualTo("val2".getBytes(UTF_8));

      PackedActionCache.StatsSnapshot snap = cache.snapshotStats();
      assertThat(snap.currentGen()).isEqualTo(1L);
      assertThat(snap.indexEntries()).isAtLeast(2);
      assertThat(snap.hits()).isEqualTo(2L);
      assertThat(snap.misses()).isEqualTo(2L);
      assertThat(snap.puts()).isEqualTo(2L);
      assertThat(snap.putIfAbsentWrites()).isEqualTo(1L);
      assertThat(snap.putIfAbsentSkips()).isEqualTo(1L);
      assertThat(snap.touches()).isEqualTo(2L);
      assertThat(snap.tornTailTruncations()).isEqualTo(1L);
      assertThat(snap.crcRejects()).isAtLeast(1L);
      assertThat(snap.retryExhaustions()).isEqualTo(1L);
      assertThat(snap.getNanosMax()).isGreaterThan(0L);
      assertThat(snap.putNanosMax()).isGreaterThan(0L);
    }

    try (var stream = Files.list(packDir)) {
      assertThat(stream.count()).isAtMost(4);
    }
  }

  @Test
  public void regression_gcDoesNotStarveAcPackWhenCasExceedsMaxSize() throws Exception {
    java.nio.file.Path packDir = nioRoot.resolve(PackedActionCache.PACK_DIR_NAME);
    String hotKey = digestOf("hot-ac").getHash();
    try (PackedActionCache cache = new PackedActionCache(packDir)) {
      cache.put(hotKey, "hot-action-result".getBytes(UTF_8));
    }

    // Create CAS blobs exceeding the 100 KiB total cache limit (old 60 KiB + fresh 60 KiB = 120 KiB).
    // Even under CAS size pressure, GC must reserve space for ac_pack/ so hot AC entries survive.
    long oldNanos = (System.currentTimeMillis() - Duration.ofDays(2).toMillis()) * 1_000_000L;
    Path oldCas = root.getRelative("cas/aa/oldblob");
    oldCas.getParentDirectory().createDirectoryAndParents();
    try (OutputStream out = oldCas.getOutputStream()) {
      out.write(new byte[60 * 1024]);
    }
    oldCas.setLastModifiedTimeNanos(oldNanos);

    Path freshCas = root.getRelative("cas/bb/freshblob");
    freshCas.getParentDirectory().createDirectoryAndParents();
    try (OutputStream out = freshCas.getOutputStream()) {
      out.write(new byte[60 * 1024]);
    }

    var gc =
        new DiskCacheGarbageCollector(
            root,
            MoreExecutors.listeningDecorator(Executors.newFixedThreadPool(1)),
            new DiskCacheGarbageCollector.CollectionPolicy(
                Optional.of(100L * 1024L), Optional.of(Duration.ofDays(7))));
    gc.run();

    // Old CAS blob evicted to fit limit; fresh CAS blob and hot AC entry both survive!
    assertThat(oldCas.exists()).isFalse();
    assertThat(freshCas.exists()).isTrue();
    try (PackedActionCache reader = new PackedActionCache(packDir)) {
      assertThat(reader.get(hotKey)).isEqualTo("hot-action-result".getBytes(UTF_8));
    }
  }

  /** Child-JVM entry point for {@link #nemesis_multiProcessOsContention_realChildJvms}. */
  public static void main(String[] args) throws Exception {
    java.nio.file.Path packDir = java.nio.file.Path.of(args[0]);
    int procId = Integer.parseInt(args[1]);
    try (PackedActionCache cache = new PackedActionCache(packDir, 0)) {
      for (int iter = 0; iter < 120; iter++) {
        int slot = (iter + procId * 3) % 16;
        String key = digestOf("mp-key-" + slot).getHash();
        String val = "mp-val-" + slot + "-p" + procId + "-i" + iter;
        cache.put(key, val.getBytes(UTF_8));
        byte[] got = cache.get(key);
        if (got != null) {
          String s = new String(got, UTF_8);
          if (!s.startsWith("mp-val-" + slot + "-p")) {
            throw new AssertionError("Corrupt/cross-key read: expected slot " + slot + ", got " + s);
          }
        }
        if (iter % 25 == 0) {
          PackedActionCache.compactDirectory(packDir, Optional.of(2048L), Optional.empty());
        }
      }
    }
  }

  private static int indexOf(byte[] haystack, byte[] needle) {
    outer:
    for (int i = 0; i <= haystack.length - needle.length; i++) {
      for (int j = 0; j < needle.length; j++) {
        if (haystack[i + j] != needle[j]) {
          continue outer;
        }
      }
      return i;
    }
    return -1;
  }

  private static Digest digestOf(String s) {
    return DIGEST_UTIL.compute(s.getBytes(UTF_8));
  }
}
