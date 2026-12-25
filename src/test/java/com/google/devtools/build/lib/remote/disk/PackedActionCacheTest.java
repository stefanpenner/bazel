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
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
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

  private static Digest digestOf(String s) {
    return DIGEST_UTIL.compute(s.getBytes(UTF_8));
  }
}
