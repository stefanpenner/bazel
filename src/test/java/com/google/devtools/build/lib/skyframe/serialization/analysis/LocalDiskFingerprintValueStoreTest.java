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

import static com.google.common.truth.Truth.assertThat;
import static java.nio.charset.StandardCharsets.UTF_8;
import static org.junit.Assert.assertThrows;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.hash.Hashing;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.KeyBytesProvider;
import com.google.devtools.build.lib.skyframe.serialization.WriteStatus;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.BaselineRecord;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.UploadContext;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.attribute.PosixFilePermission;
import java.nio.file.attribute.PosixFilePermissions;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.ExecutionException;
import java.util.stream.Stream;
import java.util.zip.CRC32;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.junit.runner.RunWith;
import org.junit.runners.JUnit4;

/** Tests for {@link LocalDiskFingerprintValueStore} and {@link LocalSkycacheMetadataStore}. */
@RunWith(JUnit4.class)
public final class LocalDiskFingerprintValueStoreTest {

  private static final int SEGMENT_MAGIC = LocalDiskFingerprintValueStore.SEGMENT_MAGIC; // "SKY5"

  @Rule public final TemporaryFolder tempFolder = new TemporaryFolder();

  @Test
  public void roundTrip_chunksAndScopedInvalidationAcrossRestarts() throws Exception {
    Path cacheDir = tempFolder.newFolder("cache").toPath();
    KeyBytesProvider chunkKey = key("chunk-key-1");
    byte[] chunkVal = "hello-chunk-payload".getBytes(UTF_8);
    KeyBytesProvider invKey = key("inv-key-1");
    byte[] invVal = "invalidation-dag-node".getBytes(UTF_8);
    String snapA = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    String snapB = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

    try (LocalDiskFingerprintValueStore writer = new LocalDiskFingerprintValueStore(cacheDir)) {
      WriteStatus s1 = writer.put(chunkKey, chunkVal);
      assertThat(s1.get()).isTrue();
      // Uncommitted staged entry must NOT be visible before flushAllSegments().
      assertThat(writer.getRawBytesOrNull(chunkKey.toBytes())).isNull();

      FingerprintValueStore invA = writer.scopedInvalidationStore(snapA, false);
      assertThat(invA.put(invKey, invVal).get()).isTrue();

      writer.flushAllSegments();
      assertThat(writer.get(chunkKey).get()).isEqualTo(chunkVal);
      assertThat(invA.get(invKey).get()).isEqualTo(invVal);
    }

    // Fresh store instance reloads published segments cleanly; snapB does not see snapA's records.
    try (LocalDiskFingerprintValueStore reader = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(reader.get(chunkKey).get()).isEqualTo(chunkVal);
      FingerprintValueStore invA = reader.scopedInvalidationStore(snapA, true);
      FingerprintValueStore invB = reader.scopedInvalidationStore(snapB, true);
      assertThat(invA.get(invKey).get()).isEqualTo(invVal);
      assertThat(invB.get(invKey).get()).isNull();
      // Read-only invalidation namespaces must not allocate staging write buffers.
      assertThat(reader.hasAllocatedWriteBufferForTesting(snapA)).isFalse();
      assertThat(reader.hasAllocatedWriteBufferForTesting(snapB)).isFalse();
    }
  }

  @Test
  public void abortAllStaging_discardsRejectedUploadEntriesAndTempFiles() throws Exception {
    Path cacheDir = tempFolder.newFolder("cache_abort").toPath();
    KeyBytesProvider rejectedKey = key("rejected-key");
    KeyBytesProvider committedKey = key("committed-key");

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(store.put(rejectedKey, "bad-value".getBytes(UTF_8)).get()).isTrue();
      // Simulate post-build consistency check failure -> command reset calls abortAllStaging().
      store.abortAllStaging();

      assertThat(store.getRawBytesOrNull(rejectedKey.toBytes())).isNull();
      try (var tmpEntries = Files.list(store.getV2Root().resolve("tmp"))) {
        assertThat(tmpEntries.toList()).isEmpty();
      }

      // A later successful upload and flush must NOT publish the previously aborted entry.
      assertThat(store.put(committedKey, "good-value".getBytes(UTF_8)).get()).isTrue();
      store.flushAllSegments();

      assertThat(store.getRawBytesOrNull(rejectedKey.toBytes())).isNull();
      assertThat(store.get(committedKey).get()).isEqualTo("good-value".getBytes(UTF_8));
    }

    try (LocalDiskFingerprintValueStore reopened = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(reopened.getRawBytesOrNull(rejectedKey.toBytes())).isNull();
      assertThat(reopened.get(committedKey).get()).isEqualTo("good-value".getBytes(UTF_8));
    }
  }

  @Test
  public void loadImmutableSegment_rejectsTruncatedAndCorruptSegmentsWithoutPoisoningIndex()
      throws Exception {
    Path cacheDir = tempFolder.newFolder("cache_corrupt").toPath();
    Path chunksDir;
    try (LocalDiskFingerprintValueStore init = new LocalDiskFingerprintValueStore(cacheDir)) {
      chunksDir = init.getV2Root().resolve("chunks");
    }

    // 1. Truncated segment (< 20 bytes) throws IOException.
    Path truncated = chunksDir.resolve("seg-00000000-0000-0000-0000-000000000001.pack");
    Files.write(truncated, new byte[] {1, 2, 3, 4});
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(cacheDir));
    Files.delete(truncated);

    // 2. Corrupt index CRC32 throws IOException.
    Path badCrc = chunksDir.resolve("seg-00000000-0000-0000-0000-000000000002.pack");
    writeRawSegment(badCrc, key("k"), "abc".getBytes(UTF_8), 0L, 3, /* corruptIndexCrc= */ true);
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(cacheDir));
    Files.delete(badCrc);

    // 3. Negative valLen in valid-CRC index throws IOException (not NegativeArraySizeException).
    Path negLen = chunksDir.resolve("seg-00000000-0000-0000-0000-000000000003.pack");
    writeRawSegment(negLen, key("k"), "abc".getBytes(UTF_8), 0L, -5, /* corruptIndexCrc= */ false);
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(cacheDir));
    Files.delete(negLen);

    // 4. Out-of-bounds offset/length throws IOException (not OOM or IllegalArgumentException).
    Path oob = chunksDir.resolve("seg-00000000-0000-0000-0000-000000000004.pack");
    writeRawSegment(
        oob, key("k"), "abc".getBytes(UTF_8), 2L, Integer.MAX_VALUE, /* corruptIndexCrc= */ false);
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(cacheDir));
    Files.delete(oob);
  }

  @Test
  public void conflictDetection_isStickyAcrossRefreshAndFlush() throws Exception {
    Path cacheDir = tempFolder.newFolder("cache_conflict").toPath();
    KeyBytesProvider sharedKey = key("conflict-key");

    // Case 1: Two independent writers staging conflicting values -> second flush fails closed
    // under gc.lock (no conflict committed to disk!).
    try (LocalDiskFingerprintValueStore w1 = new LocalDiskFingerprintValueStore(cacheDir);
        LocalDiskFingerprintValueStore w2 = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(w1.put(sharedKey, "value-alpha".getBytes(UTF_8)).get()).isTrue();
      assertThat(w2.put(sharedKey, "value-beta!".getBytes(UTF_8)).get()).isTrue();
      w1.flushAllSegments();
      assertThrows(IOException.class, w2::flushAllSegments);
      assertThat(w1.get(sharedKey).get()).isEqualTo("value-alpha".getBytes(UTF_8));
    }

    // Case 2: Stage -> concurrent writer publishes conflicting value-B -> writerA's flushAllSegments()
    // MUST fail closed under gc.lock BEFORE renaming (TLA+ InvNoCommittedConflict), keeping value-B
    // intact and uncorrupted!
    Path cacheDir2 = tempFolder.newFolder("cache_conflict_stage_refresh_flush").toPath();
    KeyBytesProvider raceKey = key("stage-refresh-flush-key");
    try (LocalDiskFingerprintValueStore writerA = new LocalDiskFingerprintValueStore(cacheDir2);
        LocalDiskFingerprintValueStore writerB = new LocalDiskFingerprintValueStore(cacheDir2)) {
      // writerA stages value-A (uncommitted).
      assertThat(writerA.put(raceKey, "value-A".getBytes(UTF_8)).get()).isTrue();
      // writerB publishes value-B for the same key.
      assertThat(writerB.put(raceKey, "value-B".getBytes(UTF_8)).get()).isTrue();
      writerB.flushAllSegments();
      // writerA attempts to flush staged value-A -> rejected BEFORE rename!
      assertThrows(IOException.class, writerA::flushAllSegments);
      assertThat(writerA.get(raceKey).get()).isEqualTo("value-B".getBytes(UTF_8));
    }

    // Case 3: Two conflicting segments pre-existing on disk (e.g. copied from external stores) MUST
    // fail closed on read and put.
    Path cacheDir3 = tempFolder.newFolder("cache_conflict_external_segs").toPath();
    Path segSrcDir = tempFolder.newFolder("cache_conflict_external_src").toPath();
    try (LocalDiskFingerprintValueStore s1 = new LocalDiskFingerprintValueStore(cacheDir3);
        LocalDiskFingerprintValueStore s2 = new LocalDiskFingerprintValueStore(segSrcDir)) {
      assertThat(s1.put(raceKey, "value-A".getBytes(UTF_8)).get()).isTrue();
      s1.flushAllSegments();
      assertThat(s2.put(raceKey, "value-B".getBytes(UTF_8)).get()).isTrue();
      s2.flushAllSegments();
      try (Stream<Path> srcSegs = Files.list(segSrcDir.resolve("v6/chunks"))) {
        Path externalSeg = srcSegs.findFirst().orElseThrow();
        Files.copy(externalSeg, cacheDir3.resolve("v6/chunks").resolve(externalSeg.getFileName()));
      }
    }
    try (LocalDiskFingerprintValueStore reader = new LocalDiskFingerprintValueStore(cacheDir3)) {
      assertThrows(IOException.class, () -> reader.get(raceKey));
      ExecutionException putEx =
          assertThrows(
              ExecutionException.class,
              () -> reader.put(raceKey, "value-A".getBytes(UTF_8)).get());
      assertThat(putEx).hasCauseThat().isInstanceOf(IOException.class);
      assertThrows(IOException.class, () -> reader.get(raceKey));
    }
  }

  @Test
  public void segmentHandle_recoversAfterUnderlyingChannelClosedAndReleasesOnStoreClose()
      throws Exception {
    Path cacheDir = tempFolder.newFolder("cache_reopen").toPath();
    KeyBytesProvider k = key("reopen-key");
    byte[] v = "recoverable-payload".getBytes(UTF_8);

    LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir);
    try {
      assertThat(store.put(k, v).get()).isTrue();
      store.flushAllSegments();
      assertThat(store.openSegmentHandleCountForTesting()).isEqualTo(1);

      // Per-command shutdown() (invoked by BuildTool after each command) must keep the persistent
      // store open for subsequent commands on the same Bazel server.
      store.shutdown();
      assertThat(store.get(k).get()).isEqualTo(v);
    } finally {
      store.close();
    }
    assertThat(store.openSegmentHandleCountForTesting()).isEqualTo(0);
    assertThrows(IOException.class, () -> store.get(k));
  }

  @Test
  public void metadataStore_skipsMalformedManifestsAndLoadsValidSibling() throws Exception {
    Path storeRoot = tempFolder.newFolder("meta_test").toPath();
    LocalSkycacheMetadataStore metaStore = new LocalSkycacheMetadataStore(storeRoot);

    String baseCommit = "1111111111111111111111111111111111111111";
    String extHash = "2222222222222222222222222222222222222222222222222222222222222222";
    String snapshot =
        LocalSkycacheWorkspaceState.computeSnapshotDigest(baseCommit, "", extHash, null);
    long evalVersion =
        LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snapshot);
    metaStore.setCurrentUploadContext(
        new UploadContext(snapshot, baseCommit, "", extHash, true, "", () -> true));
    assertThat(
            metaStore.addTopLevelTargets(
                "inv-1",
                evalVersion,
                "cfg-hash",
                false,
                "bazel-9",
                ImmutableList.of("//app:all"),
                ImmutableList.of()))
        .isTrue();

    // Plant malformed manifests: bad Unicode escape (throws IllegalArgumentException in
    // Properties.load), invalid boolean ("yes") on a complete manifest with all mandatory fields,
    // and truncated garbage.
    Path metaDir = storeRoot.resolve("metadata");
    Files.writeString(metaDir.resolve("bad-unicode.manifest"), "formatVersion=3\nk=\\u" + "ZZZZ\n");
    String validManifestContent;
    try (var files = Files.list(metaDir)) {
      Path validManifest =
          files
              .filter(p -> !p.getFileName().toString().startsWith("bad-"))
              .findFirst()
              .orElseThrow();
      validManifestContent = Files.readString(validManifest);
    }
    Files.writeString(
        metaDir.resolve("bad-bool.manifest"),
        validManifestContent.replace("clean=true", "clean=yes"));
    Files.writeString(metaDir.resolve("truncated.manifest"), "formatVersion=3\n");

    // Only the single valid manifest should be listed; bad-bool, bad-unicode, and truncated are
    // all skipped cleanly.
    assertThat(metaStore.listBaselines()).hasSize(1);
    BaselineRecord selected =
        metaStore.selectBestBaseline(
            "bazel-9", "cfg-hash", extHash, "", false, baseCommit, "", null);
    assertThat(selected).isNotNull();
    assertThat(selected.snapshotDigest()).isEqualTo(snapshot);
    assertThat(selected.evaluatingVersion())
        .isEqualTo(LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snapshot));
  }

  @Test
  public void readOnlyStore_servesPopulatedAndEmptyReadOnlyDirectoriesWithoutWrites()
      throws Exception {
    Path baseDir = tempFolder.newFolder("ro_base").toPath();
    Path emptyBaseDir = tempFolder.newFolder("ro_empty_base").toPath();
    KeyBytesProvider chunkKey = key("base-chunk");
    byte[] chunkVal = "immutable-merged-payload".getBytes(UTF_8);
    KeyBytesProvider invKey = key("base-inv");
    byte[] invVal = "immutable-invalidation-node".getBytes(UTF_8);
    String snap = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";

    try (LocalDiskFingerprintValueStore primer = new LocalDiskFingerprintValueStore(baseDir)) {
      assertThat(primer.put(chunkKey, chunkVal).get()).isTrue();
      assertThat(primer.scopedInvalidationStore(snap, false).put(invKey, invVal).get()).isTrue();
      primer.flushAllSegments();
    }

    setReadOnlyRecursive(baseDir, true);
    setReadOnlyRecursive(emptyBaseDir, true);
    try {
      // Populated read-only base dir: reads succeed, writes/flushes fail closed.
      try (LocalDiskFingerprintValueStore ro = LocalDiskFingerprintValueStore.openReadOnly(baseDir)) {
        assertThat(ro.isReadOnly()).isTrue();
        assertThat(ro.get(chunkKey).get()).isEqualTo(chunkVal);
        FingerprintValueStore inv = ro.scopedInvalidationStore(snap, true);
        assertThat(inv.get(invKey).get()).isEqualTo(invVal);
        assertThat(ro.scopedInvalidationStore("dddddddddddddddddddddddddddddddd", true).get(invKey).get())
            .isNull();
        ExecutionException putEx =
            assertThrows(ExecutionException.class, () -> ro.put(key("k2"), chunkVal).get());
        assertThat(putEx).hasCauseThat().isInstanceOf(IOException.class);
        ExecutionException invPutEx =
            assertThrows(ExecutionException.class, () -> inv.put(key("k3"), invVal).get());
        assertThat(invPutEx).hasCauseThat().isInstanceOf(IOException.class);
        assertThrows(IOException.class, ro::flushAllSegments);
      }

      // Empty read-only base dir (no v4/ directory at all): opens cleanly with zero writes.
      try (LocalDiskFingerprintValueStore emptyRo =
          LocalDiskFingerprintValueStore.openReadOnly(emptyBaseDir)) {
        assertThat(emptyRo.getRawBytesOrNull(chunkKey.toBytes())).isNull();
        assertThat(emptyRo.scopedInvalidationStore(snap, true).get(invKey).get()).isNull();
      }
      assertThat(Files.exists(emptyBaseDir.resolve("v6"))).isFalse();

      // Non-existent base dir also opens cleanly in read-only mode without creating directories.
      Path nonexistent = emptyBaseDir.resolve("never_created");
      try (LocalDiskFingerprintValueStore missingRo =
          LocalDiskFingerprintValueStore.openReadOnly(nonexistent)) {
        assertThat(missingRo.getRawBytesOrNull(chunkKey.toBytes())).isNull();
      }
      assertThat(Files.exists(nonexistent)).isFalse();
    } finally {
      setReadOnlyRecursive(baseDir, false);
      setReadOnlyRecursive(emptyBaseDir, false);
    }
  }

  @Test
  public void layeredStore_readsBaseDeduplicatesWritesAndDetectsCrossLayerConflicts()
      throws Exception {
    Path baseDir = tempFolder.newFolder("layered_base").toPath();
    Path localDir = tempFolder.newFolder("layered_local").toPath();
    KeyBytesProvider baseKey = key("shared-base-key");
    byte[] baseVal = "from-merged-main".getBytes(UTF_8);
    KeyBytesProvider deltaKey = key("pr-delta-key");
    byte[] deltaVal = "from-pr-worktree".getBytes(UTF_8);
    KeyBytesProvider conflictKey = key("cross-layer-conflict-key");
    String snap = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";

    try (LocalDiskFingerprintValueStore basePrimer = new LocalDiskFingerprintValueStore(baseDir)) {
      assertThat(basePrimer.put(baseKey, baseVal).get()).isTrue();
      assertThat(basePrimer.put(conflictKey, "base-version".getBytes(UTF_8)).get()).isTrue();
      assertThat(
              basePrimer
                  .scopedInvalidationStore(snap, false)
                  .put(key("inv-base"), "inv-val".getBytes(UTF_8))
                  .get())
          .isTrue();
      basePrimer.flushAllSegments();
    }

    // Reject aliasing baseDir == localDir.
    assertThrows(IOException.class, () -> LocalDiskFingerprintValueStore.openLayered(baseDir, baseDir));

    setReadOnlyRecursive(baseDir, true);
    try {
      LocalDiskFingerprintValueStore layered =
          LocalDiskFingerprintValueStore.openLayered(baseDir, localDir);
      try {
        // 1. Reads from read-only base layer transparently.
        assertThat(layered.get(baseKey).get()).isEqualTo(baseVal);
        assertThat(layered.scopedInvalidationStore(snap, true).get(key("inv-base")).get())
            .isEqualTo("inv-val".getBytes(UTF_8));
        // Reading base invalidation namespace must NOT create an empty dir in localDir/v6/inv.
        assertThat(Files.exists(localDir.resolve("v6/inv").resolve(snap))).isFalse();

        // 2. Writing an identical entry already present in baseDir deduplicates (no write to local).
        assertThat(layered.put(baseKey, baseVal).get()).isFalse();
        layered.flushAllSegments();
        try (Stream<Path> localSegs = Files.list(localDir.resolve("v6/chunks"))) {
          assertThat(localSegs.toList()).isEmpty();
        }

        // 3. Writing conflicting bytes for a baseDir key fails closed.
        ExecutionException conflictEx =
            assertThrows(
                ExecutionException.class,
                () -> layered.put(baseKey, "tampered-value".getBytes(UTF_8)).get());
        assertThat(conflictEx).hasCauseThat().isInstanceOf(IOException.class);

        // 4. Novel delta writes go ONLY into localDir and are readable through the layered store.
        assertThat(layered.put(deltaKey, deltaVal).get()).isTrue();
        layered.flushAllSegments();
        assertThat(layered.get(deltaKey).get()).isEqualTo(deltaVal);
        assertThat(layered.get(baseKey).get()).isEqualTo(baseVal);
        assertThat(layered.openSegmentHandleCountForTesting()).isGreaterThan(1);
      } finally {
        layered.close();
      }
      assertThat(layered.openSegmentHandleCountForTesting()).isEqualTo(0);

      // 5. Independent conflicting entry already present in localDir fails closed on layered read.
      try (LocalDiskFingerprintValueStore independentLocal =
          new LocalDiskFingerprintValueStore(localDir)) {
        assertThat(independentLocal.put(conflictKey, "local-different".getBytes(UTF_8)).get())
            .isTrue();
        independentLocal.flushAllSegments();
      }
      try (LocalDiskFingerprintValueStore layeredCheck =
          LocalDiskFingerprintValueStore.openLayered(baseDir, localDir)) {
        assertThrows(IOException.class, () -> layeredCheck.get(conflictKey));
        ExecutionException putEx =
            assertThrows(
                ExecutionException.class,
                () -> layeredCheck.put(conflictKey, "base-version".getBytes(UTF_8)).get());
        assertThat(putEx).hasCauseThat().isInstanceOf(IOException.class);
      }
    } finally {
      setReadOnlyRecursive(baseDir, false);
    }
  }

  @Test
  public void layeredMetadata_readsReadOnlyBaseAndSelectsBestBaselineAcrossLayers()
      throws Exception {
    Path baseRoot = tempFolder.newFolder("meta_base").toPath().resolve("v6");
    Path localRoot = tempFolder.newFolder("meta_local").toPath().resolve("v6");
    String extHash = "3333333333333333333333333333333333333333333333333333333333333333";
    String mergedCommit = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    String branchCommit = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

    LocalSkycacheMetadataStore baseWriter = new LocalSkycacheMetadataStore(baseRoot);
    String baseSnap =
        LocalSkycacheWorkspaceState.computeSnapshotDigest(mergedCommit, "", extHash, null);
    baseWriter.setCurrentUploadContext(
        new UploadContext(baseSnap, mergedCommit, "", extHash, true, "", () -> true));
    assertThat(
            baseWriter.addTopLevelTargets(
                "inv-base",
                LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(baseSnap),
                "cfg-hash",
                false,
                "bazel-9",
                ImmutableList.of("//..."),
                ImmutableList.of()))
        .isTrue();

    LocalSkycacheMetadataStore localWriter = new LocalSkycacheMetadataStore(localRoot);
    String localSnap =
        LocalSkycacheWorkspaceState.computeSnapshotDigest(branchCommit, "", extHash, null);
    localWriter.setCurrentUploadContext(
        new UploadContext(localSnap, branchCommit, "", extHash, true, "", () -> true));
    assertThat(
            localWriter.addTopLevelTargets(
                "inv-local",
                LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(localSnap),
                "cfg-hash",
                false,
                "bazel-9",
                ImmutableList.of("//app:all"),
                ImmutableList.of()))
        .isTrue();

    setReadOnlyRecursive(baseRoot.getParent(), true);
    try {
      LocalSkycacheMetadataStore roBase = LocalSkycacheMetadataStore.openReadOnly(baseRoot);
      assertThrows(
          IOException.class,
          () ->
              roBase.addTopLevelTargets(
                  "inv-fail", 1L, "cfg-hash", false, "bazel-9", ImmutableList.of(), ImmutableList.of()));

      List<BaselineRecord> combined = new ArrayList<>();
      combined.addAll(localWriter.listBaselines());
      combined.addAll(roBase.listBaselines());
      assertThat(combined).hasSize(2);

      // Explicit request for mergedCommit selects base layer's baseline.
      BaselineRecord explicitBase =
          LocalSkycacheMetadataStore.selectBestBaseline(
              combined, "bazel-9", "cfg-hash", extHash, "", false, branchCommit, mergedCommit, null);
      assertThat(explicitBase).isNotNull();
      assertThat(explicitBase.baseCommitSha()).isEqualTo(mergedCommit);

      // Exact HEAD match for branchCommit selects local layer's baseline.
      BaselineRecord headLocal =
          LocalSkycacheMetadataStore.selectBestBaseline(
              combined, "bazel-9", "cfg-hash", extHash, "", false, branchCommit, "", null);
      assertThat(headLocal).isNotNull();
      assertThat(headLocal.baseCommitSha()).isEqualTo(branchCommit);

      // Read-only metadata store over missing directory returns empty cleanly.
      LocalSkycacheMetadataStore roMissing =
          LocalSkycacheMetadataStore.openReadOnly(baseRoot.resolve("nonexistent"));
      assertThat(roMissing.listBaselines()).isEmpty();
    } finally {
      setReadOnlyRecursive(baseRoot.getParent(), false);
    }
  }

  @Test
  public void layeredStore_rejectsNestedRootsAndSymlinkedWritableNamespaces() throws Exception {
    Path baseDir = tempFolder.newFolder("iso_base").toPath();
    try (LocalDiskFingerprintValueStore primer = new LocalDiskFingerprintValueStore(baseDir)) {
      primer.flushAllSegments();
    }

    // 1. Nested roots in both directions (including nonexistent descendants).
    assertThrows(
        IOException.class,
        () -> LocalDiskFingerprintValueStore.openLayered(baseDir, baseDir.resolve("delta")));
    assertThrows(
        IOException.class,
        () -> LocalDiskFingerprintValueStore.openLayered(baseDir.resolve("v6"), baseDir));

    // 2. Symlinked local/v5 -> base/v5 rejected before any writes.
    Path symLocal1 = tempFolder.newFolder("iso_sym1").toPath();
    Files.createSymbolicLink(symLocal1.resolve("v6"), baseDir.resolve("v6"));
    assertThrows(
        IOException.class, () -> LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal1));

    // 3. Symlinked local/v6/tmp -> base/v6/tmp rejected.
    Path symLocal2 = tempFolder.newFolder("iso_sym2").toPath();
    Files.createDirectories(symLocal2.resolve("v6"));
    Files.createSymbolicLink(symLocal2.resolve("v6/tmp"), baseDir.resolve("v6/tmp"));
    assertThrows(
        IOException.class, () -> LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal2));

    // 4. Symlinked local/v6/metadata -> base/v6/metadata rejected by metadata store.
    Path symLocal3 = tempFolder.newFolder("iso_sym3").toPath();
    try (LocalDiskFingerprintValueStore localStore =
        LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal3)) {
      Files.createSymbolicLink(
          localStore.getV2Root().resolve("metadata"), baseDir.resolve("v6/metadata"));
      assertThrows(
          IOException.class,
          () ->
              new LocalSkycacheMetadataStore(
                  localStore.getV2Root(), localStore.getCanonicalCacheDir(), baseDir));

      // 5. Snapshot-scoped symlink local/v6/inv/<snap> -> base/v6/inv rejected BEFORE staging!
      String snap = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
      Files.createSymbolicLink(
          localStore.getV2Root().resolve("inv").resolve(snap), baseDir.resolve("v6/inv"));
      FingerprintValueStore inv = localStore.scopedInvalidationStore(snap, false);
      ExecutionException symPutEx =
          assertThrows(
              ExecutionException.class,
              () -> inv.put(key("inv-sym"), "payload".getBytes(UTF_8)).get());
      assertThat(symPutEx).hasCauseThat().isInstanceOf(IOException.class);
      localStore.abortAllStaging();

      // 6. Post-open symlink replacement of local/v6/chunks -> base/v6/chunks rejected on
      // validateWritableDirectories() and flush.
      Path chunksPath = localStore.getV2Root().resolve("chunks");
      Files.delete(chunksPath);
      Files.createSymbolicLink(chunksPath, baseDir.resolve("v6/chunks"));
      assertThrows(IOException.class, localStore::validateWritableDirectories);
    }
  }

  @Test
  public void layeredStore_deltaManifestRequiresMatchingBaseStoreIdAndDetectsBaseReplacement()
      throws Exception {
    Path baseA = tempFolder.newFolder("gen_base_a").toPath();
    Path baseB = tempFolder.newFolder("gen_base_b").toPath();
    Path localDir = tempFolder.newFolder("gen_local").toPath();
    String extHash = "4444444444444444444444444444444444444444444444444444444444444444";
    String commitA = "1111111111111111111111111111111111111111";
    String commitBranch = "2222222222222222222222222222222222222222";

    String storeIdA;
    String storeIdB;
    ImmutableList<String> baseASegments;
    try (LocalDiskFingerprintValueStore sA = new LocalDiskFingerprintValueStore(baseA);
        LocalDiskFingerprintValueStore sB = new LocalDiskFingerprintValueStore(baseB)) {
      assertThat(sA.put(key("base-a-chunk"), "chunk-a".getBytes(UTF_8)).get()).isTrue();
      sA.flushAllSegments();
      storeIdA = sA.getStoreId();
      storeIdB = sB.getStoreId();
      baseASegments = sA.getLoadedChunkSegmentNames();
      assertThat(storeIdA).isNotEmpty();
      assertThat(storeIdB).isNotEmpty();
      assertThat(storeIdA).isNotEqualTo(storeIdB);
      assertThat(baseASegments).hasSize(1);
    }

    // Publish a delta manifest in localDir bound to baseA's store.id + loaded chunk segments.
    try (LocalDiskFingerprintValueStore layered =
        LocalDiskFingerprintValueStore.openLayered(baseA, localDir)) {
      assertThat(layered.deduplicatesAgainstBase()).isTrue();
      assertThat(layered.getBaseStoreId()).isEqualTo(storeIdA);
      assertThat(layered.getBaseLoadedChunkSegmentNames()).containsExactlyElementsIn(baseASegments);
      LocalSkycacheMetadataStore localMeta =
          new LocalSkycacheMetadataStore(
              layered.getV2Root(), layered.getCanonicalCacheDir(), baseA);
      String snapBranch =
          LocalSkycacheWorkspaceState.computeSnapshotDigest(commitBranch, "", extHash, null);
      localMeta.setCurrentUploadContext(
          new UploadContext(
              snapBranch,
              commitBranch,
              "",
              extHash,
              true,
              "",
              storeIdA,
              layered::getBaseLoadedChunkSegmentNames,
              () -> true));
      assertThat(
              localMeta.addTopLevelTargets(
                  "inv-delta",
                  LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snapBranch),
                  "cfg-hash",
                  false,
                  "bazel-9",
                  ImmutableList.of("//app:all"),
                  ImmutableList.of()))
          .isTrue();

      List<BaselineRecord> localRecs = localMeta.listBaselines();
      assertThat(localRecs).hasSize(1);
      assertThat(localRecs.get(0).requiredBaseStoreId()).isEqualTo(storeIdA);
      assertThat(localRecs.get(0).requiredBaseChunkSegments())
          .containsExactlyElementsIn(baseASegments);

      // Compatible when baseA has exact segments or a superset (append-only growth).
      assertThat(
              LocalSkycacheMetadataStore.selectBestBaseline(
                  localRecs,
                  "bazel-9",
                  "cfg-hash",
                  extHash,
                  "",
                  false,
                  commitBranch,
                  "",
                  null,
                  storeIdA,
                  baseASegments))
          .isNotNull();
      assertThat(
              LocalSkycacheMetadataStore.selectBestBaseline(
                  localRecs,
                  "bazel-9",
                  "cfg-hash",
                  extHash,
                  "",
                  false,
                  commitBranch,
                  "",
                  null,
                  storeIdA,
                  ImmutableList.of(baseASegments.get(0), "seg-newer.pack")))
          .isNotNull();
      // Rejected when rolled back to an older snapshot of the SAME store.id missing the segment.
      assertThat(
              LocalSkycacheMetadataStore.selectBestBaseline(
                  localRecs,
                  "bazel-9",
                  "cfg-hash",
                  extHash,
                  "",
                  false,
                  commitBranch,
                  "",
                  null,
                  storeIdA,
                  ImmutableList.of("seg-older.pack")))
          .isNull();
      // Rejected when base rotates to baseB or when base_dir is omitted ("").
      assertThat(
              LocalSkycacheMetadataStore.selectBestBaseline(
                  localRecs,
                  "bazel-9",
                  "cfg-hash",
                  extHash,
                  "",
                  false,
                  commitBranch,
                  "",
                  null,
                  storeIdB,
                  baseASegments))
          .isNull();
      assertThat(
              LocalSkycacheMetadataStore.selectBestBaseline(
                  localRecs,
                  "bazel-9",
                  "cfg-hash",
                  extHash,
                  "",
                  false,
                  commitBranch,
                  "",
                  null,
                  "",
                  ImmutableList.of()))
          .isNull();
    }

    // Verify DirIdentity detects in-place directory replacement at the exact same pathname.
    Path slot = tempFolder.getRoot().toPath().resolve("rolling_base_slot");
    Files.move(baseA, slot);
    LocalDiskFingerprintValueStore.DirIdentity id1 =
        LocalDiskFingerprintValueStore.inspectDirIdentity(slot);
    Files.move(slot, tempFolder.getRoot().toPath().resolve("old_base_a"));
    Files.move(baseB, slot);
    LocalDiskFingerprintValueStore.DirIdentity id2 =
        LocalDiskFingerprintValueStore.inspectDirIdentity(slot);
    assertThat(id1.canonicalPath()).isEqualTo(id2.canonicalPath());
    assertThat(id1).isNotEqualTo(id2);
    assertThat(id1.storeId()).isEqualTo(storeIdA);
    assertThat(id2.storeId()).isEqualTo(storeIdB);

    // Verify in-place rollback of a segment within the SAME persistent layered store (same root,
    // v4 inode, and store.id) drops the vanished segment on refreshChunks() and rejects the delta!
    Path rollbackBase = tempFolder.newFolder("rollback_base").toPath();
    Path rollbackLocal = tempFolder.newFolder("rollback_local").toPath();
    String seg1;
    String seg2;
    String rollbackBaseId;
    try (LocalDiskFingerprintValueStore baseW = new LocalDiskFingerprintValueStore(rollbackBase)) {
      rollbackBaseId = baseW.getStoreId();
      assertThat(baseW.put(key("rb-k1"), "rb-v1".getBytes(UTF_8)).get()).isTrue();
      baseW.flushAllSegments();
      seg1 = baseW.getLoadedChunkSegmentNames().get(0);
      assertThat(baseW.put(key("rb-k2"), "rb-v2".getBytes(UTF_8)).get()).isTrue();
      baseW.flushAllSegments();
      seg2 =
          baseW.getLoadedChunkSegmentNames().stream()
              .filter(s -> !s.equals(seg1))
              .findFirst()
              .orElseThrow();
    }
    try (LocalDiskFingerprintValueStore persistentLayered =
        LocalDiskFingerprintValueStore.openLayered(rollbackBase, rollbackLocal)) {
      assertThat(persistentLayered.getBaseLoadedChunkSegmentNames()).containsExactly(seg1, seg2);
      LocalSkycacheMetadataStore rbMeta =
          new LocalSkycacheMetadataStore(
              persistentLayered.getV2Root(),
              persistentLayered.getCanonicalCacheDir(),
              rollbackBase);
      String snapRb =
          LocalSkycacheWorkspaceState.computeSnapshotDigest(commitBranch, "", extHash, null);
      rbMeta.setCurrentUploadContext(
          new UploadContext(
              snapRb,
              commitBranch,
              "",
              extHash,
              true,
              "",
              rollbackBaseId,
              persistentLayered::getBaseLoadedChunkSegmentNames,
              () -> true));
      assertThat(
              rbMeta.addTopLevelTargets(
                  "inv-rb",
                  LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snapRb),
                  "cfg-hash",
                  false,
                  "bazel-9",
                  ImmutableList.of("//app:all"),
                  ImmutableList.of()))
          .isTrue();

      // Roll back seg2 in-place while preserving rollbackBase's dir inode, v5 inode, and store.id!
      Files.delete(rollbackBase.resolve("v6/chunks").resolve(seg2));
      persistentLayered.refreshChunks();
      assertThat(persistentLayered.getBaseLoadedChunkSegmentNames()).containsExactly(seg1);
      assertThat(persistentLayered.getRawBytesOrNull(key("rb-k2").toBytes())).isNull();
      assertThat(persistentLayered.get(key("rb-k1")).get()).isEqualTo("rb-v1".getBytes(UTF_8));
      assertThat(
              LocalSkycacheMetadataStore.selectBestBaseline(
                  rbMeta.listBaselines(),
                  "bazel-9",
                  "cfg-hash",
                  extHash,
                  "",
                  false,
                  commitBranch,
                  "",
                  null,
                  persistentLayered.getBaseStoreId(),
                  persistentLayered.getBaseLoadedChunkSegmentNames()))
          .isNull();
    }
  }

  @Test
  public void layeredStore_stagedLocalWriteBlocksConflictingBaseDeduplication() throws Exception {
    Path baseDir = tempFolder.newFolder("race_base").toPath();
    Path localDir = tempFolder.newFolder("race_local").toPath();
    KeyBytesProvider k = key("staged-vs-base-key");

    // Initialize baseDir with store.id (empty chunks initially).
    try (LocalDiskFingerprintValueStore initBase = new LocalDiskFingerprintValueStore(baseDir)) {
      initBase.flushAllSegments();
    }

    try (LocalDiskFingerprintValueStore layered =
            LocalDiskFingerprintValueStore.openLayered(baseDir, localDir);
        LocalDiskFingerprintValueStore externalBaseWriter =
            new LocalDiskFingerprintValueStore(baseDir)) {
      // 1. Local stages K -> A while base lacks K.
      assertThat(layered.put(k, "value-A".getBytes(UTF_8)).get()).isTrue();
      // 2. External writer publishes K -> B into baseDir and layered refreshes base.
      assertThat(externalBaseWriter.put(k, "value-B".getBytes(UTF_8)).get()).isTrue();
      externalBaseWriter.flushAllSegments();
      layered.refreshChunks();
      // 3. Another put(K, B) MUST fail closed against local's staged K -> A rather than
      // deduplicating against base's K -> B.
      ExecutionException ex =
          assertThrows(
              ExecutionException.class, () -> layered.put(k, "value-B".getBytes(UTF_8)).get());
      assertThat(ex).hasCauseThat().isInstanceOf(IOException.class);
    }
  }

  @Test
  public void layeredStore_legacyBaseWithoutStoreIdEnforcesConflictsWithoutDeduplicating()
      throws Exception {
    Path legacyBase = tempFolder.newFolder("legacy_base").toPath();
    Path localDir = tempFolder.newFolder("legacy_local").toPath();
    KeyBytesProvider k = key("legacy-key");
    byte[] val = "legacy-val".getBytes(UTF_8);

    try (LocalDiskFingerprintValueStore primer = new LocalDiskFingerprintValueStore(legacyBase)) {
      assertThat(primer.put(k, val).get()).isTrue();
      primer.flushAllSegments();
    }
    // Remove store.id to simulate a pre-store.id legacy base directory.
    Files.delete(legacyBase.resolve("v6").resolve(LocalDiskFingerprintValueStore.STORE_ID_FILENAME));

    try (LocalDiskFingerprintValueStore layered =
        LocalDiskFingerprintValueStore.openLayered(legacyBase, localDir)) {
      assertThat(layered.deduplicatesAgainstBase()).isFalse();
      // Conflicting write against legacy base MUST still fail closed.
      ExecutionException conflictEx =
          assertThrows(
              ExecutionException.class, () -> layered.put(k, "conflict!".getBytes(UTF_8)).get());
      assertThat(conflictEx).hasCauseThat().isInstanceOf(IOException.class);
      // Matching write writes a self-contained copy into localDir instead of deduplicating.
      assertThat(layered.put(k, val).get()).isTrue();
      layered.flushAllSegments();
      try (Stream<Path> localSegs = Files.list(localDir.resolve("v6/chunks"))) {
        assertThat(localSegs.toList()).hasSize(1);
      }
    }
  }

  @Test
  public void v5Format_zstdCompressesBlocksHandlesLargeValuesAndDirect16ByteKeys() throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_zstd").toPath();
    String repeatedPayload = "//crates/starlift/pkg:target_configuration_label_value_".repeat(40);
    byte[] largeVal = ("L".repeat(90_000)).getBytes(UTF_8); // > 64 KiB single-block value
    byte[] randomVal = new byte[4096];
    for (int i = 0; i < randomVal.length; i++) {
      randomVal[i] = (byte) ((i * 73 + (i * i) * 31) ^ (i >>> 3));
    }

    // Native 16-byte keys spanning unsigned top-byte boundaries (0x00, 0x7F, 0x80, 0xFF).
    KeyBytesProvider k00 = rawKey(new byte[] {0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1});
    KeyBytesProvider k7f = rawKey(new byte[] {0x7f, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2});
    KeyBytesProvider k80 =
        rawKey(new byte[] {(byte) 0x80, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3});
    KeyBytesProvider kff =
        rawKey(new byte[] {(byte) 0xff, (byte) 0xff, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4});

    long totalRawBytes = 0;
    try (LocalDiskFingerprintValueStore writer = new LocalDiskFingerprintValueStore(cacheDir)) {
      for (int i = 0; i < 200; i++) {
        byte[] payload = (repeatedPayload + i).getBytes(UTF_8);
        totalRawBytes += payload.length;
        assertThat(writer.put(key("compressible-" + i), payload).get()).isTrue();
      }
      assertThat(writer.put(k00, "zero-bucket".getBytes(UTF_8)).get()).isTrue();
      assertThat(writer.put(k7f, "mid-signed-max".getBytes(UTF_8)).get()).isTrue();
      assertThat(writer.put(k80, largeVal).get()).isTrue();
      assertThat(writer.put(kff, randomVal).get()).isTrue();
      writer.flushAllSegments();
    }

    long packBytes;
    try (Stream<Path> segs = Files.list(cacheDir.resolve("v6/chunks"))) {
      List<Path> list = segs.toList();
      assertThat(list).hasSize(1);
      packBytes = Files.size(list.get(0));
    }
    // Compressible payloads (~450 KiB + 90 KiB largeVal) should compress to well under 25% of raw.
    assertThat(packBytes).isLessThan((totalRawBytes + largeVal.length) / 4);

    // Reopen fresh read-only mmap reader and verify every entry byte-for-byte.
    try (LocalDiskFingerprintValueStore ro = LocalDiskFingerprintValueStore.openReadOnly(cacheDir)) {
      for (int i = 0; i < 200; i++) {
        assertThat(ro.get(key("compressible-" + i)).get())
            .isEqualTo((repeatedPayload + i).getBytes(UTF_8));
      }
      assertThat(ro.get(k00).get()).isEqualTo("zero-bucket".getBytes(UTF_8));
      assertThat(ro.get(k7f).get()).isEqualTo("mid-signed-max".getBytes(UTF_8));
      assertThat(ro.get(k80).get()).isEqualTo(largeVal);
      assertThat(ro.get(kff).get()).isEqualTo(randomVal);
    }
  }

  @Test
  public void compaction_mergesSegmentsPrunesExcessManifestsAndAbortsOnConflict() throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_compact").toPath();
    String extHash = "5555555555555555555555555555555555555555555555555555555555555555";
    String c1 = "1111111111111111111111111111111111111111";
    String c2 = "2222222222222222222222222222222222222222";
    String c3 = "3333333333333333333333333333333333333333";
    String snap1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);
    String snap2 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c2, "", extHash, null);
    String snap3 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c3, "", extHash, null);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());

      // Produce 3 separate chunk segments (with overlapping identical key) + 2 inv segments in snap3.
      assertThat(store.put(key("k-shared"), "same".getBytes(UTF_8)).get()).isTrue();
      assertThat(store.put(key("k-1"), "v1".getBytes(UTF_8)).get()).isTrue();
      assertThat(store.scopedInvalidationStore(snap1, false).put(key("inv1"), "d1".getBytes(UTF_8)).get()).isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap1, c1, extHash, "cfg-linux");
      Thread.sleep(5);

      assertThat(store.put(key("k-2"), "v2".getBytes(UTF_8)).get()).isTrue();
      assertThat(store.scopedInvalidationStore(snap2, false).put(key("inv2"), "d2".getBytes(UTF_8)).get()).isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap2, c2, extHash, "cfg-linux");
      Thread.sleep(5);

      assertThat(store.put(key("k-3"), "v3".getBytes(UTF_8)).get()).isTrue();
      assertThat(store.scopedInvalidationStore(snap3, false).put(key("inv3a"), "d3a".getBytes(UTF_8)).get()).isTrue();
      store.flushAllSegments();
      // Add a second segment into snap3's inv namespace and a second config manifest.
      assertThat(store.scopedInvalidationStore(snap3, false).put(key("inv3b"), "d3b".getBytes(UTF_8)).get()).isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap3, c3, extHash, "cfg-linux");
      publishManifest(meta, snap3, c3, extHash, "cfg-win");

      assertThat(store.getLoadedChunkSegmentNames()).hasSize(3);

      // Compact retaining 1 newest manifest per config (keeps snap3 for linux & win; prunes snap1 & snap2).
      LocalDiskFingerprintValueStore.CompactionStats stats = store.compact(meta, 1);
      assertThat(stats.chunkSegmentsBefore()).isEqualTo(3);
      assertThat(stats.chunkSegmentsAfter()).isEqualTo(1);
      assertThat(stats.invNamespacesCompacted()).isEqualTo(1);
      assertThat(stats.manifestsPruned()).isEqualTo(2);
      assertThat(stats.invDirsPruned()).isEqualTo(2);

      // Verify single packfile on disk and all chunks + retained inv records intact.
      try (Stream<Path> segs = Files.list(cacheDir.resolve("v6/chunks"))) {
        assertThat(segs.toList()).hasSize(1);
      }
      assertThat(Files.exists(cacheDir.resolve("v6/inv").resolve(snap1))).isFalse();
      assertThat(Files.exists(cacheDir.resolve("v6/inv").resolve(snap2))).isFalse();
      assertThat(store.get(key("k-shared")).get()).isEqualTo("same".getBytes(UTF_8));
      assertThat(store.get(key("k-1")).get()).isEqualTo("v1".getBytes(UTF_8));
      assertThat(store.get(key("k-2")).get()).isEqualTo("v2".getBytes(UTF_8));
      assertThat(store.get(key("k-3")).get()).isEqualTo("v3".getBytes(UTF_8));
      assertThat(store.scopedInvalidationStore(snap3, true).get(key("inv3a")).get())
          .isEqualTo("d3a".getBytes(UTF_8));
      assertThat(store.scopedInvalidationStore(snap3, true).get(key("inv3b")).get())
          .isEqualTo("d3b".getBytes(UTF_8));
    }

    // Conflict abort: compaction must fail closed and preserve original segments intact.
    Path conflictDir = tempFolder.newFolder("v5_compact_conflict").toPath();
    Path conflictSrcDir = tempFolder.newFolder("v5_compact_conflict_src").toPath();
    try (LocalDiskFingerprintValueStore w1 = new LocalDiskFingerprintValueStore(conflictDir);
        LocalDiskFingerprintValueStore w2 = new LocalDiskFingerprintValueStore(conflictSrcDir)) {
      assertThat(w1.put(key("dup"), "alpha".getBytes(UTF_8)).get()).isTrue();
      w1.flushAllSegments();
      assertThat(w2.put(key("dup"), "beta!".getBytes(UTF_8)).get()).isTrue();
      w2.flushAllSegments();
      try (Stream<Path> srcSegs = Files.list(conflictSrcDir.resolve("v6/chunks"))) {
        Path externalSeg = srcSegs.findFirst().orElseThrow();
        Files.copy(
            externalSeg, conflictDir.resolve("v6/chunks").resolve(externalSeg.getFileName()));
      }
      w1.refreshChunks();
      assertThrows(IOException.class, () -> w1.compact(null, 0));
      try (Stream<Path> segs = Files.list(conflictDir.resolve("v6/chunks"))) {
        assertThat(segs.toList()).hasSize(2);
      }
    }

    // Actual cross-segment duplicate-key merging across two independent stores' identical segments.
    Path dupMergeDir = tempFolder.newFolder("v5_compact_dup_merge").toPath();
    Path dupMergeSrc = tempFolder.newFolder("v5_compact_dup_merge_src").toPath();
    try (LocalDiskFingerprintValueStore s1 = new LocalDiskFingerprintValueStore(dupMergeDir);
        LocalDiskFingerprintValueStore s2 = new LocalDiskFingerprintValueStore(dupMergeSrc)) {
      assertThat(s1.put(key("dup-same"), "identical-value".getBytes(UTF_8)).get()).isTrue();
      assertThat(s1.put(key("only-1"), "v1".getBytes(UTF_8)).get()).isTrue();
      s1.flushAllSegments();

      assertThat(s2.put(key("dup-same"), "identical-value".getBytes(UTF_8)).get()).isTrue();
      assertThat(s2.put(key("only-2"), "v2".getBytes(UTF_8)).get()).isTrue();
      s2.flushAllSegments();

      try (Stream<Path> srcSegs = Files.list(dupMergeSrc.resolve("v6/chunks"))) {
        Path extSeg = srcSegs.findFirst().orElseThrow();
        Files.copy(extSeg, dupMergeDir.resolve("v6/chunks").resolve(extSeg.getFileName()));
      }
      s1.refreshChunks();
      assertThat(s1.getLoadedChunkSegmentNames()).hasSize(2);
      LocalDiskFingerprintValueStore.CompactionStats dupStats = s1.compact(null, 0);
      assertThat(dupStats.chunkSegmentsBefore()).isEqualTo(2);
      assertThat(dupStats.chunkSegmentsAfter()).isEqualTo(1);
      assertThat(s1.get(key("dup-same")).get()).isEqualTo("identical-value".getBytes(UTF_8));
      assertThat(s1.get(key("only-1")).get()).isEqualTo("v1".getBytes(UTF_8));
      assertThat(s1.get(key("only-2")).get()).isEqualTo("v2".getBytes(UTF_8));
    }
  }

  @Test
  public void v5EdgeCases_emptyValuesDomainSeparationMalformedZstdAndUnreadableManifest()
      throws Exception {
    // 1. Empty-only segment AND empty value following oversized (>64 KiB) block round-trip cleanly.
    Path emptyDir = tempFolder.newFolder("v5_empty").toPath();
    byte[] oversized = ("X".repeat(70_000)).getBytes(UTF_8);
    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(emptyDir)) {
      assertThat(store.put(key("only-empty"), new byte[0]).get()).isTrue();
      store.flushAllSegments();

      assertThat(store.put(key("big-before-empty"), oversized).get()).isTrue();
      assertThat(store.put(key("empty-after-big"), new byte[0]).get()).isTrue();
      store.flushAllSegments();

      LocalDiskFingerprintValueStore.CompactionStats cs = store.compact(null, 0);
      assertThat(cs.chunkSegmentsAfter()).isEqualTo(1);
    }
    try (LocalDiskFingerprintValueStore ro = LocalDiskFingerprintValueStore.openReadOnly(emptyDir)) {
      assertThat(ro.get(key("only-empty")).get()).isEmpty();
      assertThat(ro.get(key("big-before-empty")).get()).isEqualTo(oversized);
      assertThat(ro.get(key("empty-after-big")).get()).isEmpty();
    }

    // 2. Domain separation: variable-length key x and 16-byte key SHA256(x)[0..16] NEVER alias!
    Path domainDir = tempFolder.newFolder("v5_domain").toPath();
    KeyBytesProvider varKey = key("variable-length-key-x");
    byte[] shaPrefix16 = java.util.Arrays.copyOf(
        Hashing.sha256().hashBytes(varKey.toBytes()).asBytes(), 16);
    KeyBytesProvider native16Key = rawKey(shaPrefix16);
    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(domainDir)) {
      assertThat(store.put(varKey, "from-variable-domain".getBytes(UTF_8)).get()).isTrue();
      assertThat(store.put(native16Key, "from-native16-domain".getBytes(UTF_8)).get()).isTrue();
      store.flushAllSegments();
      assertThat(store.get(varKey).get()).isEqualTo("from-variable-domain".getBytes(UTF_8));
      assertThat(store.get(native16Key).get()).isEqualTo("from-native16-domain".getBytes(UTF_8));
    }
    try (LocalDiskFingerprintValueStore ro = LocalDiskFingerprintValueStore.openReadOnly(domainDir)) {
      assertThat(ro.get(varKey).get()).isEqualTo("from-variable-domain".getBytes(UTF_8));
      assertThat(ro.get(native16Key).get()).isEqualTo("from-native16-domain".getBytes(UTF_8));
    }

    // 3. Malformed ZSTD frame translates ZstdException -> checked IOException; oversized storedLen
    // for ZSTD is rejected at open time.
    Path zstdBadDir = tempFolder.newFolder("v5_bad_zstd").toPath();
    Path zstdChunks;
    try (LocalDiskFingerprintValueStore init = new LocalDiskFingerprintValueStore(zstdBadDir)) {
      zstdChunks = init.getV2Root().resolve("chunks");
    }
    Path badFrame = zstdChunks.resolve("seg-00000000-0000-0000-0000-000000000005.pack");
    writeRawZstdSegment(badFrame, key("zk"), new byte[] {1, 2, 3, 4, 5}, /* rawLen= */ 10);
    try (LocalDiskFingerprintValueStore reader = new LocalDiskFingerprintValueStore(zstdBadDir)) {
      assertThrows(IOException.class, () -> reader.get(key("zk")));
    }
    Files.delete(badFrame);

    Path oversizedStored = zstdChunks.resolve("seg-00000000-0000-0000-0000-000000000006.pack");
    writeRawZstdSegment(oversizedStored, key("zk"), new byte[] {1, 2, 3, 4, 5, 6}, /* rawLen= */ 3);
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(zstdBadDir));
    Files.delete(oversizedStored);

    // 4. Unreadable manifest aborts compaction pruning cleanly without deleting inv/ directories!
    // Uses deterministic manifestInputOpener hook so it works reliably even under root/privileged
    // environments where chmod 000 would still be readable.
    Path pruneIoDir = tempFolder.newFolder("v5_prune_io").toPath();
    String extHash = "6666666666666666666666666666666666666666666666666666666666666666";
    String c1 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    String snap1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);
    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(pruneIoDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());
      assertThat(store.scopedInvalidationStore(snap1, false).put(key("i"), "d".getBytes(UTF_8)).get()).isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap1, c1, extHash, "cfg-1");
      Path unreadable = store.getV2Root().resolve("metadata").resolve("unreadable.manifest");
      Files.writeString(unreadable, "formatVersion=3\n");
      LocalSkycacheMetadataStore.setManifestInputOpenerForTesting(
          p -> {
            if (p.equals(unreadable)) {
              throw new IOException("Injected manifest read I/O failure");
            }
            return Files.newInputStream(p);
          });
      try {
        assertThrows(IOException.class, () -> store.compact(meta, 1));
        assertThat(Files.isDirectory(store.getV2Root().resolve("inv").resolve(snap1))).isTrue();
      } finally {
        LocalSkycacheMetadataStore.setManifestInputOpenerForTesting(null);
      }
    }
  }

  @Test
  public void deduplicatedInvalidationWritesSurviveConcurrentPruning() throws Exception {
    // Regression test for P1.1: a writer whose invalidation records were initially already present
    // on disk (both full deduplication and partial deduplication) must re-publish them under
    // gc.lock if a concurrent compactor pruned the snapshot directory before publication.
    Path cacheDir = tempFolder.newFolder("v5_p1_1_dedup_prune").toPath();
    String extHash = "7777777777777777777777777777777777777777777777777777777777777777";
    String c1 = "1111111111111111111111111111111111111111";
    String c2 = "2222222222222222222222222222222222222222";
    String snap1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);
    String snap2 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c2, "", extHash, null);

    // 1. Publish snap1 with invalidation record K1.
    try (LocalDiskFingerprintValueStore init = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(init.getV2Root());
      assertThat(
              init.scopedInvalidationStore(snap1, false).put(key("k1"), "v1".getBytes(UTF_8)).get())
          .isTrue();
      init.flushAllSegments();
      publishManifest(meta, snap1, c1, extHash, "cfg-1");
    }

    // 2. Writer A begins a second upload for snap1: K1 is already on disk, K2 is novel.
    try (LocalDiskFingerprintValueStore writerA = new LocalDiskFingerprintValueStore(cacheDir);
        LocalDiskFingerprintValueStore compactorB = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore metaA = new LocalSkycacheMetadataStore(writerA.getV2Root());
      LocalSkycacheMetadataStore metaB = new LocalSkycacheMetadataStore(compactorB.getV2Root());

      // Writer A puts K1 (already committed -> returns false, but still stages for prune safety).
      assertThat(
              writerA
                  .scopedInvalidationStore(snap1, false)
                  .put(key("k1"), "v1".getBytes(UTF_8))
                  .get())
          .isFalse();

      // Compactor B publishes a newer baseline snap2 and prunes snap1 (deleting v6/inv/<snap1>).
      Thread.sleep(5);
      assertThat(
              compactorB
                  .scopedInvalidationStore(snap2, false)
                  .put(key("k2"), "v2".getBytes(UTF_8))
                  .get())
          .isTrue();
      compactorB.flushAllSegments();
      publishManifest(metaB, snap2, c2, extHash, "cfg-1");
      LocalDiskFingerprintValueStore.CompactionStats stats = compactorB.compact(metaB, 1);
      assertThat(stats.manifestsPruned()).isEqualTo(1);
      assertThat(stats.invDirsPruned()).isEqualTo(1);
      assertThat(Files.exists(writerA.getV2Root().resolve("inv").resolve(snap1))).isFalse();

      // Writer A now acquires gc.lock, flushes, and publishes manifest for snap1.
      metaA.setCurrentUploadContext(
          new UploadContext(
              snap1,
              c1,
              "",
              extHash,
              true,
              "",
              "",
              ImmutableList::of,
              () -> {
                writerA.flushAllSegments();
                return true;
              },
              writerA::acquireExclusiveStoreLock,
              null,
              null,
              ImmutableSortedMap.of()));
      assertThat(
              metaA.addTopLevelTargets(
                  "inv-repub",
                  LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snap1),
                  "cfg-1",
                  false,
                  "bazel-10",
                  ImmutableList.of("//..."),
                  ImmutableList.of()))
          .isTrue();
    }

    // 3. Fresh reader must find BOTH manifest snap1 AND invalidation key k1!
    try (LocalDiskFingerprintValueStore reader = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(reader.getV2Root());
      assertThat(meta.listBaselines().stream().anyMatch(b -> b.snapshotDigest().equals(snap1)))
          .isTrue();
      assertThat(reader.scopedInvalidationStore(snap1, true).get(key("k1")).get())
          .isEqualTo("v1".getBytes(UTF_8));
    }
  }

  @Test
  public void layeredFlushRefreshesBaseChunksAndDetectsConflictsAndRollback() throws Exception {
    // Regression test for P1.2: base publication between local staging and flush must be detected
    // without requiring callers to manually invoke refreshChunks().
    Path baseDir = tempFolder.newFolder("v5_p1_2_base").toPath();
    Path localDir = tempFolder.newFolder("v5_p1_2_local").toPath();

    try (LocalDiskFingerprintValueStore baseWriter = new LocalDiskFingerprintValueStore(baseDir);
        LocalDiskFingerprintValueStore layered =
            LocalDiskFingerprintValueStore.openLayered(baseDir, localDir)) {
      assertThat(layered.put(key("race-k"), "local-val".getBytes(UTF_8)).get()).isTrue();

      // Independent base writer commits a conflicting value for the same key before layered flush.
      assertThat(baseWriter.put(key("race-k"), "base-val".getBytes(UTF_8)).get()).isTrue();
      baseWriter.flushAllSegments();

      // Flushing layered store without manual refresh must fail and NOT commit a conflicting pack.
      assertThrows(IOException.class, layered::flushAllSegments);
      try (Stream<Path> s = Files.list(layered.getV2Root().resolve("chunks"))) {
        assertThat(s.toList()).isEmpty();
      }
    }

    // Also verify rollback of a base segment used for deduplication aborts flush.
    Path baseDir2 = tempFolder.newFolder("v5_p1_2_base_rb").toPath();
    Path localDir2 = tempFolder.newFolder("v5_p1_2_local_rb").toPath();
    try (LocalDiskFingerprintValueStore baseWriter = new LocalDiskFingerprintValueStore(baseDir2)) {
      assertThat(baseWriter.put(key("dedup-k"), "shared-val".getBytes(UTF_8)).get()).isTrue();
      baseWriter.flushAllSegments();
    }
    try (LocalDiskFingerprintValueStore layered =
        LocalDiskFingerprintValueStore.openLayered(baseDir2, localDir2)) {
      // Deduplicates against base segment.
      assertThat(layered.put(key("dedup-k"), "shared-val".getBytes(UTF_8)).get()).isFalse();
      // Delete base segment out from under layered store before flush.
      try (Stream<Path> s = Files.list(baseDir2.resolve("v6/chunks"))) {
        for (Path p : s.toList()) {
          Files.delete(p);
        }
      }
      assertThrows(IOException.class, layered::flushAllSegments);
    }
  }

  @Test
  public void directorySyncFailurePreventsDestructiveCleanup() throws Exception {
    // Regression test for P1.3: genuine directory fsync failures must propagate and prevent
    // destructive deletion of original segments or invalidation directories.
    Path cacheDir = tempFolder.newFolder("v5_p1_3_dirsync").toPath();
    String extHash = "8888888888888888888888888888888888888888888888888888888888888888";
    String c1 = "1111111111111111111111111111111111111111";
    String c2 = "2222222222222222222222222222222222222222";
    String snap1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);
    String snap2 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c2, "", extHash, null);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());
      assertThat(store.put(key("a"), "va".getBytes(UTF_8)).get()).isTrue();
      assertThat(
              store.scopedInvalidationStore(snap1, false).put(key("i1"), "d1".getBytes(UTF_8)).get())
          .isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap1, c1, extHash, "cfg-1");

      Thread.sleep(5);
      assertThat(store.put(key("b"), "vb".getBytes(UTF_8)).get()).isTrue();
      assertThat(
              store.scopedInvalidationStore(snap2, false).put(key("i2"), "d2".getBytes(UTF_8)).get())
          .isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap2, c2, extHash, "cfg-1");

      Path chunksDir = store.getV2Root().resolve("chunks");
      Path metaDir = store.getV2Root().resolve("metadata");
      List<String> origChunkSegs = store.getLoadedChunkSegmentNames();
      assertThat(origChunkSegs).hasSize(2);

      // 1. Fail sync on chunksDir during compaction -> original segments must NOT be deleted!
      LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(
          dir -> {
            if (dir.equals(chunksDir)) {
              throw new IOException("Injected chunksDir fsync failure");
            }
          });
      try {
        assertThrows(IOException.class, () -> store.compact(null, 0));
        for (String orig : origChunkSegs) {
          assertThat(Files.exists(chunksDir.resolve(orig))).isTrue();
        }
      } finally {
        LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(null);
      }

      // 2. Fail sync on metaDir after manifest unlink -> snap1 inv dir must NOT be deleted!
      // AND a retry while metaDir sync still fails (now with pruned == 0!) must ALSO fail and
      // preserve snap1 inv dir (Round-3 P1.2)!
      LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(
          dir -> {
            if (dir.equals(metaDir)) {
              throw new IOException("Injected metaDir fsync failure");
            }
          });
      try {
        assertThrows(IOException.class, () -> store.compact(meta, 1));
        assertThat(Files.isDirectory(store.getV2Root().resolve("inv").resolve(snap1))).isTrue();
        // Retry compaction while metaDir sync still fails: manifest was already unlinked
        // (pruned == 0), so unconditional syncDirectoryRequired(metaDir) must still block cleanup!
        assertThrows(IOException.class, () -> store.compact(meta, 1));
        assertThat(Files.isDirectory(store.getV2Root().resolve("inv").resolve(snap1))).isTrue();
      } finally {
        LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(null);
      }

      // Once metaDir sync succeeds, retry completes cleanly and removes snap1 inv dir.
      LocalDiskFingerprintValueStore.CompactionStats afterRecovery = store.compact(meta, 1);
      assertThat(afterRecovery.invDirsPruned()).isEqualTo(1);
      assertThat(Files.exists(store.getV2Root().resolve("inv").resolve(snap1))).isFalse();

      // 3. Round-3 P1.3: failed segment publication dir sync followed by deduplicating retry must
      // still enforce durability before publishing a dependent manifest!
      String c3 = "3333333333333333333333333333333333333333";
      String snap3 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c3, "", extHash, null);
      Path snap3Dir = store.getV2Root().resolve("inv").resolve(snap3);
      assertThat(store.put(key("c3-chunk"), "c3-val".getBytes(UTF_8)).get()).isTrue();
      assertThat(
              store.scopedInvalidationStore(snap3, false).put(key("i3"), "d3".getBytes(UTF_8)).get())
          .isTrue();
      LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(
          dir -> {
            if (dir.equals(snap3Dir)) {
              throw new IOException("Injected inv/snap3 fsync failure");
            }
          });
      try {
        // Attempt 1 renames seg-*.pack into inv/snap3, then fails syncDirectoryRequired(snap3Dir).
        assertThrows(IOException.class, store::flushAllSegments);
        // Attempt 2 deduplicates against the renamed pack on disk; must STILL fail dir sync!
        assertThat(store.put(key("c3-chunk"), "c3-val".getBytes(UTF_8)).get()).isFalse();
        assertThat(
                store
                    .scopedInvalidationStore(snap3, false)
                    .put(key("i3"), "d3".getBytes(UTF_8))
                    .get())
            .isFalse();
        assertThrows(IOException.class, store::flushAllSegments);
      } finally {
        LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(null);
      }
      // Once dir sync recovers, deduplicating retry succeeds cleanly.
      assertThat(
              store.scopedInvalidationStore(snap3, false).put(key("i3"), "d3".getBytes(UTF_8)).get())
          .isFalse();
      store.flushAllSegments();
      assertThat(store.scopedInvalidationStore(snap3, true).get(key("i3")).get())
          .isEqualTo("d3".getBytes(UTF_8));

      // Round-4 P1: transient attribute I/O errors on leaf OR parent directory in the durability
      // chain must fail closed (never silently skip syncDirectoryRequired!).
      Path invRoot = store.getV2Root().resolve("inv");
      for (Path failingPath : ImmutableList.of(snap3Dir, invRoot)) {
        assertThat(
                store
                    .scopedInvalidationStore(snap3, false)
                    .put(key("i3"), "d3".getBytes(UTF_8))
                    .get())
            .isFalse();
        LocalDiskFingerprintValueStore.setDirectoryAttributeReaderForTesting(
            dir -> {
              if (dir.equals(failingPath)) {
                throw new IOException("Injected dir attribute I/O error on " + failingPath);
              }
              return Files.readAttributes(
                  dir,
                  java.nio.file.attribute.BasicFileAttributes.class,
                  java.nio.file.LinkOption.NOFOLLOW_LINKS);
            });
        try {
          assertThrows(IOException.class, store::flushAllSegments);
        } finally {
          LocalDiskFingerprintValueStore.setDirectoryAttributeReaderForTesting(null);
        }
      }
    }

    // 4. Round-3 P1.1: manifest attribute I/O error fails closed during pruning without deleting
    // live invalidation directories!
    Path attrIoDir = tempFolder.newFolder("v5_p1_1_attr_io").toPath();
    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(attrIoDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());
      assertThat(
              store.scopedInvalidationStore(snap1, false).put(key("i1"), "d1".getBytes(UTF_8)).get())
          .isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap1, c1, extHash, "cfg-1");
      Path manifestFile;
      try (Stream<Path> s = Files.list(store.getV2Root().resolve("metadata"))) {
        manifestFile = s.findFirst().orElseThrow();
      }
      LocalSkycacheMetadataStore.setManifestAttributeReaderForTesting(
          p -> {
            if (p.equals(manifestFile)) {
              throw new IOException("Injected manifest stat/attribute I/O error");
            }
            return Files.readAttributes(
                p,
                java.nio.file.attribute.BasicFileAttributes.class,
                java.nio.file.LinkOption.NOFOLLOW_LINKS);
          });
      try {
        assertThrows(IOException.class, () -> store.compact(meta, 1));
        assertThat(Files.isDirectory(store.getV2Root().resolve("inv").resolve(snap1))).isTrue();
      } finally {
        LocalSkycacheMetadataStore.setManifestAttributeReaderForTesting(null);
      }
    }
  }

  @Test
  public void corruptedStagedPayloadRejectedBeforeRename() throws Exception {
    // Regression test for P1.4: flipping a payload byte in a staged temporary pack before flush
    // must be caught by block/value CRC verification and never enter v6/chunks/.
    Path cacheDir = tempFolder.newFolder("v5_p1_4_corrupt_staged").toPath();
    byte[] incompressible = new byte[65537];
    new java.util.Random(42L).nextBytes(incompressible);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(store.put(key("big-novel"), incompressible).get()).isTrue();
      List<Path> stagedTemps;
      try (Stream<Path> s = Files.list(store.getV2Root().resolve("tmp"))) {
        stagedTemps = s.filter(p -> p.getFileName().toString().endsWith(".pack.tmp")).toList();
      }
      assertThat(stagedTemps).hasSize(1);
      // Flip a byte inside the already-written staged block on disk.
      Path tmpPack = stagedTemps.get(0);
      byte[] raw = Files.readAllBytes(tmpPack);
      raw[1024] ^= (byte) 0xFF;
      Files.write(tmpPack, raw);

      assertThrows(IOException.class, store::flushAllSegments);
      // Verify nothing was renamed into v6/chunks/ and staging temp was cleaned up.
      try (Stream<Path> s = Files.list(store.getV2Root().resolve("chunks"))) {
        assertThat(s.toList()).isEmpty();
      }
      assertThat(Files.exists(tmpPack)).isFalse();
    }
  }

  @Test
  public void concurrentMultiSegmentReadsSucceedDuringCompaction() throws Exception {
    // Regression test for P2.1: snapshot-wide retention prevents spurious "MappedSegment closed"
    // read errors when compaction replaces multiple segments concurrently.
    Path cacheDir = tempFolder.newFolder("v5_p2_1_concurrent_reads").toPath();
    byte[] largeVal = new byte[2 * 1024 * 1024];
    java.util.Arrays.fill(largeVal, (byte) 'Z');

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(store.put(key("large-k"), largeVal).get()).isTrue();
      store.flushAllSegments();
      for (int i = 0; i < 8; i++) {
        assertThat(store.put(key("small-" + i), ("val-" + i).getBytes(UTF_8)).get()).isTrue();
        store.flushAllSegments();
      }

      java.util.concurrent.atomic.AtomicBoolean running =
          new java.util.concurrent.atomic.AtomicBoolean(true);
      java.util.concurrent.atomic.AtomicReference<Throwable> failure =
          new java.util.concurrent.atomic.AtomicReference<>();
      List<Thread> readers = new ArrayList<>();
      for (int t = 0; t < 8; t++) {
        final int tid = t;
        Thread reader =
            new Thread(
                () -> {
                  try {
                    while (running.get() && failure.get() == null) {
                      assertThat(store.get(key("large-k")).get()).hasLength(largeVal.length);
                      assertThat(store.get(key("small-" + tid)).get())
                          .isEqualTo(("val-" + tid).getBytes(UTF_8));
                    }
                  } catch (Throwable e) {
                    failure.compareAndSet(null, e);
                  }
                });
        reader.start();
        readers.add(reader);
      }

      try {
        Thread.sleep(15);
        store.compact(null, 0);
        // Add another segment and compact a second time while readers stay active.
        assertThat(store.put(key("extra-k"), "extra".getBytes(UTF_8)).get()).isTrue();
        store.flushAllSegments();
        Thread.sleep(10);
        store.compact(null, 0);
      } finally {
        running.set(false);
        for (Thread reader : readers) {
          reader.join();
        }
      }
      assertThat(failure.get()).isNull();
    }
  }

  @Test
  public void symlinkManifestsIgnoredConsistentlyAndAbandonedCompactionTempsRecovered()
      throws Exception {
    // Regression tests for P2.2 and P2.6.
    Path cacheDir = tempFolder.newFolder("v5_p2_2_6_misc").toPath();
    String extHash = "9999999999999999999999999999999999999999999999999999999999999999";
    String c1 = "1111111111111111111111111111111111111111";
    String snap1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());
      publishManifest(meta, snap1, c1, extHash, "cfg-1");

      // Move real manifest outside metaDir and replace with a symlink -> both listBaselines() and
      // pruneExcessManifests() must consistently ignore symlinked manifests.
      Path metaDir = store.getV2Root().resolve("metadata");
      Path realManifest;
      try (Stream<Path> s = Files.list(metaDir)) {
        realManifest = s.findFirst().orElseThrow();
      }
      Path movedOutside = tempFolder.newFile("external.manifest").toPath();
      Files.move(realManifest, movedOutside, java.nio.file.StandardCopyOption.REPLACE_EXISTING);
      Files.createSymbolicLink(realManifest, movedOutside);
      assertThat(meta.listBaselines()).isEmpty();

      // Plant abandoned compaction spool temp files -> compact() under gc.lock must clean them up.
      Path tmpDir = store.getV2Root().resolve("tmp");
      Path ab1 = tmpDir.resolve("compact-seg-dead.pack.tmp");
      Path ab2 = tmpDir.resolve("compact-blk-dead.tmp");
      Path ab3 = tmpDir.resolve("compact-idx-dead.tmp");
      Files.writeString(ab1, "stale");
      Files.writeString(ab2, "stale");
      Files.writeString(ab3, "stale");

      store.compact(null, 0);
      assertThat(Files.exists(ab1)).isFalse();
      assertThat(Files.exists(ab2)).isFalse();
      assertThat(Files.exists(ab3)).isFalse();
    }
  }

  @Test
  public void markAndSweepChunkGcShrinksSingleSegmentPackAndPrunesMismatchedConfigs()
      throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_chunk_gc").toPath();
    String extHash = "abababababababababababababababababababababababababababababababab";
    String c1 = "1111111111111111111111111111111111111111";
    String c2 = "2222222222222222222222222222222222222222";
    String snap1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);
    String snap2 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c2, "", extHash, null);

    byte[] deadBig = new byte[200 * 1024];
    new java.util.Random(7L).nextBytes(deadBig);
    byte[] sharedVal = "shared-live-chunk".getBytes(UTF_8);
    byte[] snap2Val = "snap2-live-chunk".getBytes(UTF_8);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());

      // Baseline 1: deadBig + sharedVal (legacy manifest without live keys).
      assertThat(store.put(key("dead-k"), deadBig).get()).isTrue();
      assertThat(store.put(key("shared-k"), sharedVal).get()).isTrue();
      assertThat(
              store.scopedInvalidationStore(snap1, false).put(key("i1"), "d1".getBytes(UTF_8)).get())
          .isTrue();
      store.flushAllSegments();
      publishManifest(meta, snap1, c1, extHash, "cfg-1");

      // Baseline 2 (tracked upload for cfg-1): deduplicates shared-k and writes snap2-k, then
      // compact into a SINGLE pack BEFORE GC so GC actually exercises single-segment sweeping!
      Thread.sleep(5);
      store.beginUploadKeyTracking();
      assertThat(store.put(key("shared-k"), sharedVal).get()).isFalse();
      assertThat(store.put(key("snap2-k"), snap2Val).get()).isTrue();
      assertThat(
              store.scopedInvalidationStore(snap2, false).put(key("i2"), "d2".getBytes(UTF_8)).get())
          .isTrue();
      String m2Id =
          publishManifestWithLiveKeys(
              store, meta, snap2, c2, extHash, "cfg-1", ImmutableList.of("//..."));
      // Also publish a DIFFERENT config manifest (cfg-2) for snap2 without live keys.
      publishManifest(meta, snap2, c2, extHash, "cfg-2");

      // Compact into 1 oversized pack (> 200 KiB) BEFORE triggering mark-and-sweep GC!
      store.compact(null, 0);
      assertThat(store.getLoadedChunkSegmentNames()).hasSize(1);
      long bytesBeforeGc = store.getLoadedChunkTotalBytes();
      assertThat(bytesBeforeGc).isGreaterThan(190 * 1024L);
      // Upload key tracker must already have been released to null after writeLiveKeysFile().
      assertThat(store.hasUploadKeyTrackerForTesting()).isFalse();

      // 1. Fail-closed check: if metaDir sync fails, GC must abort BEFORE touching chunks or inv/!
      Path metaDir = store.getV2Root().resolve("metadata");
      LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(
          dir -> {
            if (dir.equals(metaDir)) {
              throw new IOException("Injected metaDir sync failure during chunk GC");
            }
          });
      try {
        assertThrows(IOException.class, () -> store.compactWithLiveChunkGc(meta, m2Id, 2));
        assertThat(store.getRawBytesOrNull(key("dead-k").toBytes())).isEqualTo(deadBig);
        assertThat(Files.isDirectory(store.getV2Root().resolve("inv").resolve(snap1))).isTrue();
      } finally {
        LocalDiskFingerprintValueStore.setDirectorySyncerForTesting(null);
      }

      // 2. Successful single-segment GC shrinks 1 oversized pack -> 1 small pack, drops dead-k,
      //    keeps shared-k + snap2-k, prunes snap1 AND cfg-2 manifests, and deletes v6/inv/<snap1>!
      LocalDiskFingerprintValueStore.CompactionStats stats =
          store.compactWithLiveChunkGc(meta, m2Id, 2);
      assertThat(stats.chunksRewritten()).isTrue();
      assertThat(stats.chunkSegmentsBefore()).isEqualTo(1);
      assertThat(stats.chunkSegmentsAfter()).isEqualTo(1);
      assertThat(stats.invDirsPruned()).isEqualTo(1);
      assertThat(store.getLoadedChunkTotalBytes()).isLessThan(16 * 1024L);
      assertThat(store.getRawBytesOrNull(key("dead-k").toBytes())).isNull();
      assertThat(store.get(key("shared-k")).get()).isEqualTo(sharedVal);
      assertThat(store.get(key("snap2-k")).get()).isEqualTo(snap2Val);
      assertThat(Files.exists(store.getV2Root().resolve("inv").resolve(snap1))).isFalse();
      assertThat(Files.isDirectory(store.getV2Root().resolve("inv").resolve(snap2))).isTrue();
      List<LocalSkycacheMetadataStore.BaselineRecord> remaining = meta.listBaselines();
      assertThat(remaining).hasSize(1);
      assertThat(remaining.get(0).manifestFileId()).isEqualTo(m2Id);
    }
  }

  @Test
  public void crossProcessGcAndReinsertionRejectStaleLocalDedupOnFlush() throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_xproc_dedup_gc").toPath();
    String extHash = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";
    String c1 = "1111111111111111111111111111111111111111";
    String c2 = "2222222222222222222222222222222222222222";
    String snap1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);
    String snap2 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c2, "", extHash, null);
    KeyBytesProvider keyK = key("shared-chunk-K");
    byte[] valA = "payload-A".getBytes(UTF_8);
    byte[] valB = "payload-B-different".getBytes(UTF_8);

    // Seed K -> A in seg-1 via initial upload.
    try (LocalDiskFingerprintValueStore seed = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(seed.getV2Root());
      seed.beginUploadKeyTracking();
      assertThat(seed.put(keyK, valA).get()).isTrue();
      publishManifestWithLiveKeys(
          seed, meta, snap1, c1, extHash, "cfg-1", ImmutableList.of("//a"));
    }

    // 1. Process A deduplicates K -> A (all-deduplicated path!), then Process B sweeps K via GC.
    //    Process A's flush MUST fail closed rather than publishing a dangling manifest!
    try (LocalDiskFingerprintValueStore procA = new LocalDiskFingerprintValueStore(cacheDir);
        LocalDiskFingerprintValueStore procB = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore metaB = new LocalSkycacheMetadataStore(procB.getV2Root());
      assertThat(procA.put(keyK, valA).get()).isFalse();

      Thread.sleep(5);
      procB.beginUploadKeyTracking();
      assertThat(procB.put(key("only-B"), "val-B".getBytes(UTF_8)).get()).isTrue();
      String mBId =
          publishManifestWithLiveKeys(
              procB, metaB, snap2, c2, extHash, "cfg-1", ImmutableList.of("//b"));
      procB.compactWithLiveChunkGc(metaB, mBId, /* retainManifests= */ 1);
      assertThat(procB.getRawBytesOrNull(keyK.toBytes())).isNull();

      IOException ex = assertThrows(IOException.class, procA::flushAllSegments);
      assertThat(ex.getMessage()).contains("Local chunk segment used for deduplication vanished");
    }

    // 2. Sweep + reinsertion of DIFFERENT payload B under the same key K:
    //    Process A deduplicates K -> A, Process B sweeps K, Process C inserts K -> B.
    //    Process A MUST STILL fail closed on flush rather than accepting replacement payload B!
    KeyBytesProvider keyK2 = key("reused-key-K2");
    try (LocalDiskFingerprintValueStore seed2 = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(seed2.put(keyK2, valA).get()).isTrue();
      seed2.flushAllSegments();
    }
    try (LocalDiskFingerprintValueStore procA = new LocalDiskFingerprintValueStore(cacheDir);
        LocalDiskFingerprintValueStore procB = new LocalDiskFingerprintValueStore(cacheDir);
        LocalDiskFingerprintValueStore procC = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore metaB = new LocalSkycacheMetadataStore(procB.getV2Root());
      assertThat(procA.put(keyK2, valA).get()).isFalse();

      // Process B sweeps K2 via GC.
      Thread.sleep(5);
      procB.beginUploadKeyTracking();
      assertThat(procB.put(key("only-B2"), "val-B2".getBytes(UTF_8)).get()).isTrue();
      String mB2Id =
          publishManifestWithLiveKeys(
              procB, metaB, snap2, c2, extHash, "cfg-1", ImmutableList.of("//b2"));
      procB.compactWithLiveChunkGc(metaB, mB2Id, /* retainManifests= */ 1);

      // Process C reinserts K2 with DIFFERENT payload valB!
      procC.refreshChunks();
      assertThat(procC.put(keyK2, valB).get()).isTrue();
      procC.flushAllSegments();

      // Process A MUST fail closed because its deduplicated local segment vanished!
      IOException ex = assertThrows(IOException.class, procA::flushAllSegments);
      assertThat(ex.getMessage()).contains("Local chunk segment used for deduplication vanished");
    }
  }

  @Test
  public void repeatedUploadsSameSnapshotPruneSupersededManifestAndPreserveClosure()
      throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_same_snap_gc").toPath();
    String extHash = "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd";
    String c1 = "1111111111111111111111111111111111111111";
    String snap = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());

      // Upload A: //a -> chunkA
      store.beginUploadKeyTracking();
      assertThat(store.put(key("chunk-A"), "val-A".getBytes(UTF_8)).get()).isTrue();
      String mA =
          publishManifestWithLiveKeys(
              store, meta, snap, c1, extHash, "cfg-1", ImmutableList.of("//a"));
      Thread.sleep(5);

      // Upload B: //b -> chunkB (same snapshot + config!)
      store.beginUploadKeyTracking();
      assertThat(store.put(key("chunk-B"), "val-B".getBytes(UTF_8)).get()).isTrue();
      String mB =
          publishManifestWithLiveKeys(
              store, meta, snap, c1, extHash, "cfg-1", ImmutableList.of("//b"));
      Thread.sleep(5);

      // Upload C: //c -> chunkC (same snapshot + config!)
      store.beginUploadKeyTracking();
      assertThat(store.put(key("chunk-C"), "val-C".getBytes(UTF_8)).get()).isTrue();
      String mC =
          publishManifestWithLiveKeys(
              store, meta, snap, c1, extHash, "cfg-1", ImmutableList.of("//c"));

      // Run GC retaining 2 newest manifests: MUST keep mC + mB, durably prune mA, sweep chunk-A,
      // and preserve 100% of chunk-B + chunk-C!
      LocalDiskFingerprintValueStore.CompactionStats stats =
          store.compactWithLiveChunkGc(meta, mC, /* retainManifests= */ 2);
      assertThat(stats.chunksRewritten()).isTrue();
      assertThat(stats.manifestsPruned()).isEqualTo(1);
    }

    // Reopen fresh store and verify every surviving manifest's full dependency closure.
    try (LocalDiskFingerprintValueStore reopened = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(reopened.getV2Root());
      List<LocalSkycacheMetadataStore.BaselineRecord> surviving = meta.listBaselines();
      assertThat(surviving).hasSize(2);
      assertThat(surviving.stream().map(LocalSkycacheMetadataStore.BaselineRecord::targetsCsv))
          .containsExactly("//b", "//c");
      assertThat(reopened.getRawBytesOrNull(key("chunk-A").toBytes())).isNull();
      assertThat(reopened.get(key("chunk-B")).get()).isEqualTo("val-B".getBytes(UTF_8));
      assertThat(reopened.get(key("chunk-C")).get()).isEqualTo("val-C".getBytes(UTF_8));
    }
  }

  @Test
  public void crossJvmRestartSharedGcWindowRetainsTwoNewestAcrossRestarts() throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_xjvm_gc_window").toPath();
    String extHash = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";
    String c1 = "1111111111111111111111111111111111111111";
    String c2 = "2222222222222222222222222222222222222222";
    String c3 = "3333333333333333333333333333333333333333";
    String s1 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);
    String s2 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c2, "", extHash, null);
    String s3 = LocalSkycacheWorkspaceState.computeSnapshotDigest(c3, "", extHash, null);

    // JVM 1 publishes s1.
    try (LocalDiskFingerprintValueStore jvm1 = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta1 = new LocalSkycacheMetadataStore(jvm1.getV2Root());
      jvm1.beginUploadKeyTracking();
      assertThat(jvm1.put(key("k1"), "v1".getBytes(UTF_8)).get()).isTrue();
      publishManifestWithLiveKeys(
          jvm1, meta1, s1, c1, extHash, "cfg-1", ImmutableList.of("//..."));
    }
    Thread.sleep(5);

    // JVM 2 publishes s2.
    String m2;
    try (LocalDiskFingerprintValueStore jvm2 = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta2 = new LocalSkycacheMetadataStore(jvm2.getV2Root());
      jvm2.beginUploadKeyTracking();
      assertThat(jvm2.put(key("k2"), "v2".getBytes(UTF_8)).get()).isTrue();
      m2 =
          publishManifestWithLiveKeys(
              jvm2, meta2, s2, c2, extHash, "cfg-1", ImmutableList.of("//..."));
    }
    Thread.sleep(5);

    // JVM 3 opens fresh (zero in-memory history!), publishes s3, and runs GC (retain=2).
    // Durable v6/live/<id>.keys MUST preserve BOTH s3 AND s2 across restarts while sweeping s1!
    String m3;
    try (LocalDiskFingerprintValueStore jvm3 = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta3 = new LocalSkycacheMetadataStore(jvm3.getV2Root());
      jvm3.beginUploadKeyTracking();
      assertThat(jvm3.put(key("k3"), "v3".getBytes(UTF_8)).get()).isTrue();
      m3 =
          publishManifestWithLiveKeys(
              jvm3, meta3, s3, c3, extHash, "cfg-1", ImmutableList.of("//..."));
      LocalDiskFingerprintValueStore.CompactionStats stats =
          jvm3.compactWithLiveChunkGc(meta3, m3, /* retainManifests= */ 2);
      assertThat(stats.chunksRewritten()).isTrue();
      assertThat(stats.manifestsPruned()).isEqualTo(1);
    }

    try (LocalDiskFingerprintValueStore reopened = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(reopened.getV2Root());
      assertThat(
              meta.listBaselines().stream()
                  .map(LocalSkycacheMetadataStore.BaselineRecord::manifestFileId))
          .containsExactly(m2, m3);
      assertThat(reopened.getRawBytesOrNull(key("k1").toBytes())).isNull();
      assertThat(reopened.get(key("k2")).get()).isEqualTo("v2".getBytes(UTF_8));
      assertThat(reopened.get(key("k3")).get()).isEqualTo("v3".getBytes(UTF_8));
    }
  }

  @Test
  public void native16DedupRejectsCrc32CollisionOnLocalAndLayeredBase() throws Exception {
    // Concrete equal-length CRC32 collision pair (both have CRC32 = 0x70732d36).
    byte[] payloadA = hexBytes("d9ad43fa5c5f72fe");
    byte[] payloadB = hexBytes("627dfb7a67042c78");
    assertThat(LocalDiskFingerprintValueStore.computeCrc32(payloadA))
        .isEqualTo(LocalDiskFingerprintValueStore.computeCrc32(payloadB));
    byte[] key16 = hexBytes("0102030405060708090a0b0c0d0e0f10");

    // 1. Committed local record must reject CRC32-colliding conflicting payload.
    Path localDir = tempFolder.newFolder("v5_crc_local").toPath();
    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(localDir)) {
      assertThat(store.put(rawKey(key16), payloadA).get()).isTrue();
      store.flushAllSegments();
      ExecutionException ex =
          assertThrows(
              ExecutionException.class, () -> store.put(rawKey(key16), payloadB).get());
      assertThat(ex).hasCauseThat().isInstanceOf(IOException.class);
    }

    // 2. Layered base record must ALSO reject CRC32-colliding conflicting payload.
    Path workLocalDir = tempFolder.newFolder("v5_crc_work").toPath();
    try (LocalDiskFingerprintValueStore layered =
        LocalDiskFingerprintValueStore.openLayered(localDir, workLocalDir)) {
      ExecutionException ex =
          assertThrows(
              ExecutionException.class, () -> layered.put(rawKey(key16), payloadB).get());
      assertThat(ex).hasCauseThat().isInstanceOf(IOException.class);
    }
  }

  @Test
  public void native16DedupDetectsCorruptedCommittedPayloadAfterReopen() throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_corrupt_dedup").toPath();
    byte[] key16 = hexBytes("a1a2a3a4a5a6a7a8b1b2b3b4b5b6b7b8");
    byte[] payload = ("exact-committed-payload-" + "Z".repeat(256)).getBytes(UTF_8);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(store.put(rawKey(key16), payload).get()).isTrue();
      store.flushAllSegments();
    }

    // Flip a byte inside the committed payload block at offset 0 (leaving index & footer intact!).
    Path chunksDir = cacheDir.resolve("v6").resolve("chunks");
    Path segPath;
    try (Stream<Path> s = Files.list(chunksDir)) {
      segPath = s.filter(p -> p.getFileName().toString().endsWith(".pack")).findFirst().orElseThrow();
    }
    byte[] raw = Files.readAllBytes(segPath);
    raw[0] ^= 0xFF;
    Files.write(segPath, raw);

    try (LocalDiskFingerprintValueStore reopened = new LocalDiskFingerprintValueStore(cacheDir)) {
      ExecutionException ex =
          assertThrows(
              ExecutionException.class, () -> reopened.put(rawKey(key16), payload).get());
      assertThat(ex).hasCauseThat().isInstanceOf(IOException.class);
    }
  }

  @Test
  public void sharedStoreLockWorksOnReadOnlyBaseAndSerializesWithExclusiveLock() throws Exception {
    Path baseDir = tempFolder.newFolder("v5_shared_ro_base").toPath();
    try (LocalDiskFingerprintValueStore writer = new LocalDiskFingerprintValueStore(baseDir)) {
      assertThat(writer.put(key("k"), "v".getBytes(UTF_8)).get()).isTrue();
      writer.flushAllSegments();
    }

    setReadOnlyRecursive(baseDir, true);
    try (LocalDiskFingerprintValueStore roBase = LocalDiskFingerprintValueStore.openReadOnly(baseDir)) {
      // Must acquire shared lock on chmod a-w base without writing anything, and serialize against
      // a competing exclusive lock acquirer.
      java.util.concurrent.CountDownLatch sharedHeld = new java.util.concurrent.CountDownLatch(1);
      java.util.concurrent.CountDownLatch exclusiveAcquired =
          new java.util.concurrent.CountDownLatch(1);
      java.util.concurrent.atomic.AtomicReference<Throwable> threadErr =
          new java.util.concurrent.atomic.AtomicReference<>();
      try (LocalDiskFingerprintValueStore.StoreLock shared = roBase.acquireSharedStoreLock()) {
        assertThat(roBase.get(key("k")).get()).isEqualTo("v".getBytes(UTF_8));
        sharedHeld.countDown();
        Thread contender =
            new Thread(
                () -> {
                  try (LocalDiskFingerprintValueStore other =
                          LocalDiskFingerprintValueStore.openReadOnly(baseDir);
                      LocalDiskFingerprintValueStore.StoreLock s2 =
                          other.acquireSharedStoreLock()) {
                    exclusiveAcquired.countDown();
                  } catch (Throwable t) {
                    threadErr.compareAndSet(null, t);
                  }
                });
        contender.start();
        // Second thread in the same JVM waits on PROCESS_LOCKS while first holds lock.
        assertThat(exclusiveAcquired.await(150, java.util.concurrent.TimeUnit.MILLISECONDS))
            .isFalse();
        shared.close();
        assertThat(exclusiveAcquired.await(5, java.util.concurrent.TimeUnit.SECONDS)).isTrue();
        contender.join(5000);
        assertThat(threadErr.get()).isNull();
      }
    } finally {
      setReadOnlyRecursive(baseDir, false);
    }

    // Also verify competing exclusive lock on writable store blocks while read-only reader holds
    // shared lock, AND populated mutable store missing gc.lock fails closed!
    try (LocalDiskFingerprintValueStore roBase = LocalDiskFingerprintValueStore.openReadOnly(baseDir);
        LocalDiskFingerprintValueStore rwWriter = new LocalDiskFingerprintValueStore(baseDir)) {
      java.util.concurrent.CountDownLatch writerAcquired =
          new java.util.concurrent.CountDownLatch(1);
      java.util.concurrent.atomic.AtomicReference<Throwable> writerErr =
          new java.util.concurrent.atomic.AtomicReference<>();
      try (LocalDiskFingerprintValueStore.StoreLock shared = roBase.acquireSharedStoreLock()) {
        Thread writerThread =
            new Thread(
                () -> {
                  try (LocalDiskFingerprintValueStore.StoreLock excl =
                      rwWriter.acquireExclusiveStoreLock()) {
                    writerAcquired.countDown();
                  } catch (Throwable t) {
                    writerErr.compareAndSet(null, t);
                  }
                });
        writerThread.start();
        assertThat(writerAcquired.await(150, java.util.concurrent.TimeUnit.MILLISECONDS)).isFalse();
        shared.close();
        assertThat(writerAcquired.await(5, java.util.concurrent.TimeUnit.SECONDS)).isTrue();
        writerThread.join(5000);
        assertThat(writerErr.get()).isNull();
      }
    }

    // Deleting gc.lock from a populated MUTABLE store must cause read-only shared lock to fail
    // closed — even for a stale-empty persistent reader opened BEFORE the store was populated!
    Path staleBaseDir = tempFolder.newFolder("v5_stale_empty_ro").toPath();
    try (LocalDiskFingerprintValueStore staleRo =
        LocalDiskFingerprintValueStore.openReadOnly(staleBaseDir)) {
      // Initially empty -> lockless NOOP succeeds.
      try (LocalDiskFingerprintValueStore.StoreLock noop = staleRo.acquireSharedStoreLock()) {
        assertThat(staleRo.getLoadedChunkSegmentNames()).isEmpty();
      }
      // Another process populates the store, then gc.lock disappears while store remains mutable.
      try (LocalDiskFingerprintValueStore populator =
          new LocalDiskFingerprintValueStore(staleBaseDir)) {
        assertThat(populator.put(key("k-stale"), "v".getBytes(UTF_8)).get()).isTrue();
        populator.flushAllSegments();
      }
      Files.delete(staleBaseDir.resolve("v6").resolve("gc.lock"));
      // Cached loadedSegmentCount() is still 0, but fresh disk check MUST detect populated store
      // and fail closed!
      IOException ex = assertThrows(IOException.class, staleRo::acquireSharedStoreLock);
      assertThat(ex.getMessage()).contains("missing gc.lock");

      // Once store is affirmatively chmod a-w immutable, lockless read succeeds cleanly.
      setReadOnlyRecursive(staleBaseDir, true);
      try (LocalDiskFingerprintValueStore.StoreLock immLock = staleRo.acquireSharedStoreLock()) {
        staleRo.refreshChunks();
        assertThat(staleRo.get(key("k-stale")).get()).isEqualTo("v".getBytes(UTF_8));
      } finally {
        setReadOnlyRecursive(staleBaseDir, false);
      }
    }

    // Injected attribute I/O failure on gc.lock must also fail closed.
    Path gcLockPath = baseDir.resolve("v6").resolve("gc.lock");
    LocalDiskFingerprintValueStore.setDirectoryAttributeReaderForTesting(
        p -> {
          if (p.equals(gcLockPath)) {
            throw new IOException("Injected stat error on gc.lock");
          }
          return Files.readAttributes(
              p,
              java.nio.file.attribute.BasicFileAttributes.class,
              java.nio.file.LinkOption.NOFOLLOW_LINKS);
        });
    try (LocalDiskFingerprintValueStore roStatFail =
        LocalDiskFingerprintValueStore.openReadOnly(baseDir)) {
      IOException ex = assertThrows(IOException.class, roStatFail::acquireSharedStoreLock);
      assertThat(ex.getMessage()).contains("Injected stat error on gc.lock");
    } finally {
      LocalDiskFingerprintValueStore.setDirectoryAttributeReaderForTesting(null);
    }
  }

  @Test
  public void sidecarPruningBoundsRepeatedIdenticalUploadsThroughPostPublishMaintenance()
      throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_sidecar_bound").toPath();
    String extHash = "1212121212121212121212121212121212121212121212121212121212121212";
    String c1 = "1111111111111111111111111111111111111111";
    String snap = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());
      // Place foreign files in v6/live/ AND v6/inv/ to verify pruning never deletes user files.
      Path foreignKeyFile = store.getV2Root().resolve("live").resolve("backup.keys");
      Files.writeString(foreignKeyFile, "foreign-user-file");
      Path foreignInvDir = store.getV2Root().resolve("inv").resolve("backup");
      Files.createDirectories(foreignInvDir);
      Path foreignInvPack = foreignInvDir.resolve("seg-archive.pack");
      Files.writeString(foreignInvPack, "foreign-pack");
      Path foreignCustomPackInHexDir =
          store.getV2Root().resolve("inv").resolve("99".repeat(32)).resolve("seg-custom.pack");
      Files.createDirectories(foreignCustomPackInHexDir.getParent());
      Files.writeString(foreignCustomPackInHexDir, "foreign-pack-2");

      // 1. Exercise compactThreshold=1, retainBaselines=0 across 5 identical uploads.
      for (int i = 0; i < 5; i++) {
        Thread.sleep(5);
        store.beginUploadKeyTracking();
        store.put(key("k-const"), "v-const".getBytes(UTF_8)).get();
        String mId =
            publishManifestWithLiveKeys(
                store, meta, snap, c1, extHash, "cfg-1", ImmutableList.of("//..."));
        LocalSkycacheServicesSupplier.runPostPublishMaintenance(
            store,
            meta,
            mId,
            /* gcEnabled= */ true,
            /* maxChunksMb= */ 1024,
            /* compactThreshold= */ 1,
            /* retainBaselines= */ 0,
            /* reporter= */ null);
      }
      assertThat(meta.listBaselines()).hasSize(2);
      assertThat(Files.exists(foreignKeyFile)).isTrue();
      assertThat(Files.exists(foreignInvPack)).isTrue();
      assertThat(Files.exists(foreignCustomPackInHexDir)).isTrue();
      try (Stream<Path> liveFiles = Files.list(store.getV2Root().resolve("live"))) {
        assertThat(
                liveFiles
                    .map(p -> p.getFileName().toString())
                    .filter(n -> n.endsWith(".keys") && !n.equals("backup.keys"))
                    .count())
            .isEqualTo(2L);
      }

      // 2. Exercise compactThreshold=0 across 4 DISTINCT snapshots with deduplicated chunks:
      //    manifests, v6/live/*.keys, AND v6/inv/<snap> MUST ALL be bounded to 2 while preserving
      //    foreign files!
      for (int i = 2; i <= 5; i++) {
        Thread.sleep(5);
        String ci = String.valueOf(i).repeat(40);
        String si = LocalSkycacheWorkspaceState.computeSnapshotDigest(ci, "", extHash, null);
        store.beginUploadKeyTracking();
        store.put(key("k-const"), "v-const".getBytes(UTF_8)).get();
        store.scopedInvalidationStore(si, false).put(key("inv-" + i), ("d" + i).getBytes(UTF_8)).get();
        String mId =
            publishManifestWithLiveKeys(
                store, meta, si, ci, extHash, "cfg-1", ImmutableList.of("//..."));
        LocalSkycacheServicesSupplier.runPostPublishMaintenance(
            store,
            meta,
            mId,
            /* gcEnabled= */ true,
            /* maxChunksMb= */ 1024,
            /* compactThreshold= */ 0,
            /* retainBaselines= */ 2,
            /* reporter= */ null);
      }
      assertThat(meta.listBaselines()).hasSize(2);
      assertThat(Files.exists(foreignKeyFile)).isTrue();
      assertThat(Files.exists(foreignInvPack)).isTrue();
      assertThat(Files.exists(foreignCustomPackInHexDir)).isTrue();
      try (Stream<Path> liveFiles = Files.list(store.getV2Root().resolve("live"))) {
        assertThat(
                liveFiles
                    .map(p -> p.getFileName().toString())
                    .filter(n -> n.endsWith(".keys") && !n.equals("backup.keys"))
                    .count())
            .isEqualTo(2L);
      }
      try (Stream<Path> invDirs = Files.list(store.getV2Root().resolve("inv"))) {
        assertThat(
                invDirs
                    .filter(Files::isDirectory)
                    .map(p -> p.getFileName().toString())
                    .filter(n -> !n.equals("backup") && !n.equals("99".repeat(32)))
                    .count())
            .isEqualTo(2L);
      }

      // 3. Copy a valid pack to a foreign name `seg-custom.pack` inside a RETAINED snapshot dir,
      //    add a second managed pack so retained-namespace compaction runs, and verify the foreign
      //    valid pack survives compaction untouched!
      String retainedSnap = meta.listBaselines().get(0).snapshotDigest();
      Path retainedInvDir = store.getV2Root().resolve("inv").resolve(retainedSnap);
      Path existingManagedPack;
      try (Stream<Path> s = Files.list(retainedInvDir)) {
        existingManagedPack =
            s.filter(p -> p.getFileName().toString().endsWith(".pack")).findFirst().orElseThrow();
      }
      Path foreignRetainedPack = retainedInvDir.resolve("seg-custom.pack");
      Files.copy(existingManagedPack, foreignRetainedPack);
      // Write a second managed pack into retainedSnap so compact(null, 0) compacts retainedSnap.
      store
          .scopedInvalidationStore(retainedSnap, false)
          .put(key("inv-second-pack"), "second".getBytes(UTF_8))
          .get();
      store.flushAllSegments();
      LocalDiskFingerprintValueStore.CompactionStats compactStats = store.compact(null, 0);
      assertThat(compactStats.invNamespacesCompacted()).isEqualTo(1);
      assertThat(Files.exists(foreignRetainedPack)).isTrue();
    }
  }

  @Test
  public void unreadableDirectoryWarningFromGitLsFilesFailsClosed() throws Exception {
    Path repo = tempFolder.newFolder("v5_unreadable_dir_git").toPath();
    runGitChecked(repo, "init", "-q");
    runGitChecked(repo, "config", "user.email", "test@example.com");
    runGitChecked(repo, "config", "user.name", "Test");
    Files.writeString(repo.resolve("BUILD"), "load(':vendor/defs.bzl', 'NAME')\n");
    runGitChecked(repo, "add", ".");
    runGitChecked(repo, "commit", "-q", "-m", "init");
    String baseSha = runGitChecked(repo, "rev-parse", "HEAD").trim();

    Path vendor = repo.resolve("vendor");
    Files.createDirectories(vendor);
    Files.writeString(vendor.resolve("defs.bzl"), "NAME = 'first'\n");
    // Execute-only directory (chmod 0111): files inside are readable by path, yet `git ls-files`
    // exits 0 while emitting a permission-denied warning on stderr!
    Files.setPosixFilePermissions(vendor, PosixFilePermissions.fromString("--x--x--x"));
    try {
      IOException ex =
          assertThrows(
              IOException.class,
              () -> LocalSkycacheWorkspaceState.computeDiffFromBaseline(repo, baseSha, null, null));
      assertThat(ex.getMessage()).contains("diagnostics");
    } finally {
      Files.setPosixFilePermissions(vendor, PosixFilePermissions.fromString("rwxr-xr-x"));
    }
  }

  @Test
  public void untrackedNestedGitRepoFailsClosedDuringWorkspaceDiff() throws Exception {
    Path repo = tempFolder.newFolder("v5_nested_git_repo").toPath();
    runGitChecked(repo, "init", "-q");
    runGitChecked(repo, "config", "user.email", "test@example.com");
    runGitChecked(repo, "config", "user.name", "Test");
    Files.writeString(repo.resolve("BUILD"), "load(':vendor/dep/defs.bzl', 'NAME')\n");
    runGitChecked(repo, "add", ".");
    runGitChecked(repo, "commit", "-q", "-m", "init");
    String baseSha = runGitChecked(repo, "rev-parse", "HEAD").trim();

    // Create an untracked nested Git repository inside vendor/dep/.
    Path nested = repo.resolve("vendor/dep");
    Files.createDirectories(nested);
    runGitChecked(nested, "init", "-q");
    Files.writeString(nested.resolve("defs.bzl"), "NAME = 'first'\n");

    IOException ex =
        assertThrows(
            IOException.class,
            () -> LocalSkycacheWorkspaceState.computeDiffFromBaseline(repo, baseSha, null, null));
    assertThat(ex.getMessage()).contains("nested Git repository");
  }

  @Test
  public void gitSubprocessDeadlineBoundsElapsedTimeEvenWithBlockedStdinAndDescendantPipe() {
    // 1. Basic timeout without stdin.
    LocalSkycacheWorkspaceState.GitResult res1 =
        LocalSkycacheWorkspaceState.runCommandWithDeadline(
            ImmutableList.of("/bin/sh", "-c", "echo partial; sleep 5"),
            /* stdinData= */ null,
            /* timeoutMillis= */ 150L);
    assertThat(res1.exitCode()).isEqualTo(-1);
    assertThat(res1.stdout()).isEmpty();

    // 2. 4 MiB blocked stdin + child shell spawning descendant `sleep 4` inheriting stdin pipe.
    //    Caller MUST return near the 150 ms deadline instead of blocking 4 seconds!
    byte[] bigStdin = new byte[4 * 1024 * 1024];
    java.util.Arrays.fill(bigStdin, (byte) 'a');
    long startMs = System.currentTimeMillis();
    LocalSkycacheWorkspaceState.GitResult res2 =
        LocalSkycacheWorkspaceState.runCommandWithDeadline(
            ImmutableList.of("/bin/sh", "-c", "sleep 4; echo done"),
            bigStdin,
            /* timeoutMillis= */ 150L);
    long elapsedMs = System.currentTimeMillis() - startMs;
    assertThat(res2.exitCode()).isEqualTo(-1);
    assertThat(res2.stdout()).isEmpty();
    assertThat(elapsedMs).isLessThan(1500L);
  }

  @Test
  public void failedWorkspacePrefixLookupConservativelyMarksAncestorsChanged() throws Exception {
    Path repo = tempFolder.newFolder("v5_nested_prefix_fail").toPath();
    runGitChecked(repo, "init", "-q");
    runGitChecked(repo, "config", "user.email", "test@example.com");
    runGitChecked(repo, "config", "user.name", "Test");
    // Repo root has committed `new/old`, while nested workspace `nested/` does NOT have `new/`.
    Files.createDirectories(repo.resolve("new"));
    Files.writeString(repo.resolve("new/old"), "root-level\n");
    Files.createDirectories(repo.resolve("nested"));
    Files.writeString(repo.resolve("nested/BUILD"), "# nested ws\n");
    runGitChecked(repo, "add", ".");
    runGitChecked(repo, "commit", "-q", "-m", "init");
    String baseSha = runGitChecked(repo, "rev-parse", "HEAD").trim();

    Path nestedWs = repo.resolve("nested");
    Files.createDirectories(nestedWs.resolve("new"));
    Files.writeString(nestedWs.resolve("new/a"), "newly-created-in-nested\n");

    // Inject failure on `git rev-parse --show-prefix`: MUST NOT fall back to empty prefix (which
    // would falsely match repo-root `HEAD:new`!), MUST conservatively mark `new` changed!
    LocalSkycacheWorkspaceState.setGitCommandRunnerForTesting(
        (ws, stdin, args) -> {
          if (args.length >= 2 && args[0].equals("rev-parse") && args[1].equals("--show-prefix")) {
            return new LocalSkycacheWorkspaceState.GitResult(
                1, new byte[0], "injected prefix failure".getBytes(UTF_8));
          }
          return LocalSkycacheWorkspaceState.defaultRunGitWithStdin(ws, stdin, args);
        });
    try {
      LocalSkycacheWorkspaceState.WorkspaceDiff diff =
          LocalSkycacheWorkspaceState.computeDiffFromBaseline(nestedWs, baseSha, null, null);
      assertThat(diff.structuralOrUntrackedInternalPaths()).containsExactly("new/a");
      assertThat(diff.changedStructuralDirInternalPaths()).containsExactly("new");
    } finally {
      LocalSkycacheWorkspaceState.setGitCommandRunnerForTesting(null);
    }
  }

  @Test
  public void multiPackRolloverDuringGcAndCompaction() throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_multipack_rollover").toPath();
    String extHash = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
    String c1 = "1111111111111111111111111111111111111111";
    String snap = LocalSkycacheWorkspaceState.computeSnapshotDigest(c1, "", extHash, null);

    LocalDiskFingerprintValueStore.setMaxIndexEntriesPerPackForTesting(10);
    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      LocalSkycacheMetadataStore meta = new LocalSkycacheMetadataStore(store.getV2Root());
      // Dead keys + 35 live keys across 2 initial segments.
      for (int i = 0; i < 15; i++) {
        assertThat(store.put(key("dead-" + i), ("dead-val-" + i).getBytes(UTF_8)).get()).isTrue();
      }
      store.flushAllSegments();

      store.beginUploadKeyTracking();
      for (int i = 0; i < 35; i++) {
        assertThat(store.put(key("live-" + i), ("live-val-" + i).getBytes(UTF_8)).get()).isTrue();
      }
      String mId =
          publishManifestWithLiveKeys(
              store, meta, snap, c1, extHash, "cfg-1", ImmutableList.of("//..."));

      LocalDiskFingerprintValueStore.CompactionStats stats =
          store.compactWithLiveChunkGc(meta, mId, /* retainManifests= */ 1);
      assertThat(stats.chunksRewritten()).isTrue();
      // Segment 1 had 0 live keys (dropped zero-copy); 35 live entries in segment 2 roll over
      // into 4 verified packs (10 + 10 + 10 + 5)!
      assertThat(stats.chunkSegmentsDroppedZeroCopy()).isEqualTo(1);
      assertThat(stats.chunkSegmentsAfter()).isEqualTo(4);
      assertThat(stats.bytesWritten()).isGreaterThan(0L);
    } finally {
      LocalDiskFingerprintValueStore.setMaxIndexEntriesPerPackForTesting(0);
    }

    try (LocalDiskFingerprintValueStore reopened = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(reopened.getLoadedChunkSegmentNames()).hasSize(4);
      for (int i = 0; i < 15; i++) {
        assertThat(reopened.getRawBytesOrNull(key("dead-" + i).toBytes())).isNull();
      }
      for (int i = 0; i < 35; i++) {
        assertThat(reopened.get(key("live-" + i)).get())
            .isEqualTo(("live-val-" + i).getBytes(UTF_8));
      }
    }
  }

  @Test
  public void parallelLockFreeExactDedupAndShardedBlockCacheEvictionStress() throws Exception {
    Path cacheDir = tempFolder.newFolder("v5_parallel_dedup").toPath();
    // Write ~10 MiB of incompressible random 50 KiB values across 200 keys so multiple 64 KiB
    // blocks populate and evict across the 16-shard 64 MiB BlockCache under 8-thread contention.
    int numKeys = 200;
    List<byte[]> keys16 = new ArrayList<>(numKeys);
    List<byte[]> vals = new ArrayList<>(numKeys);
    java.util.Random rng = new java.util.Random(42L);
    for (int i = 0; i < numKeys; i++) {
      byte[] k = new byte[16];
      ByteBuffer.wrap(k).putLong(0x0102030405060708L).putLong(i);
      keys16.add(k);
      byte[] v = new byte[50 * 1024];
      rng.nextBytes(v);
      vals.add(v);
    }

    try (LocalDiskFingerprintValueStore store = new LocalDiskFingerprintValueStore(cacheDir)) {
      for (int i = 0; i < numKeys; i++) {
        assertThat(store.put(rawKey(keys16.get(i)), vals.get(i)).get()).isTrue();
      }
      store.flushAllSegments();

      java.util.concurrent.atomic.AtomicReference<Throwable> failure =
          new java.util.concurrent.atomic.AtomicReference<>();
      List<Thread> workers = new ArrayList<>();
      for (int t = 0; t < 8; t++) {
        Thread worker =
            new Thread(
                () -> {
                  try {
                    for (int round = 0; round < 2; round++) {
                      for (int i = 0; i < numKeys; i++) {
                        assertThat(store.put(rawKey(keys16.get(i)), vals.get(i)).get()).isFalse();
                        assertThat(store.get(rawKey(keys16.get(i))).get()).isEqualTo(vals.get(i));
                      }
                    }
                  } catch (Throwable e) {
                    failure.compareAndSet(null, e);
                  }
                });
        worker.start();
        workers.add(worker);
      }
      for (Thread w : workers) {
        w.join();
      }
      assertThat(failure.get()).isNull();

      // Verify exact lock-free dedup still rejects a conflicting value immediately.
      byte[] tampered = vals.get(0).clone();
      tampered[0] ^= 0x01;
      assertThrows(
          ExecutionException.class, () -> store.put(rawKey(keys16.get(0)), tampered).get());
    }
  }

  @Test
  public void untrackedFilesUnderBazelIgnoreIncludedAndBatchedTreeCheckNonAsciiSound()
      throws Exception {
    Path repo = tempFolder.newFolder("v5_bazelignore_batch_git").toPath();
    runGitChecked(repo, "init", "-q");
    runGitChecked(repo, "config", "user.email", "test@example.com");
    runGitChecked(repo, "config", "user.name", "Test");
    runGitChecked(repo, "config", "core.quotepath", "false");
    Files.writeString(repo.resolve(".gitignore"), "generated/\n");
    // Even though generated is in .bazelignore, a parent BUILD can explicitly load(":generated/defs.bzl").
    Files.writeString(repo.resolve(".bazelignore"), "generated\n");
    Files.createDirectories(repo.resolve("existing_dir"));
    Files.writeString(repo.resolve("existing_dir/a.txt"), "a\n");
    Files.createDirectories(repo.resolve("dir with space"));
    Files.writeString(repo.resolve("dir with space/a.txt"), "s\n");
    // Commit a directory whose UTF-8 name is the double-encoded spelling of "café" ("cafÃ©") so
    // a newly created "café" directory MUST NOT falsely match the baseline tree!
    Files.createDirectories(repo.resolve("cafÃ©"));
    Files.writeString(repo.resolve("cafÃ©/base.txt"), "double-encoded\n");
    runGitChecked(repo, "add", ".");
    runGitChecked(repo, "commit", "-q", "-m", "init");
    String baseSha = runGitChecked(repo, "rev-parse", "HEAD").trim();

    Files.createDirectories(repo.resolve("generated"));
    Files.writeString(repo.resolve("generated/defs.bzl"), "NAME = 'first'\n");
    Files.createDirectories(repo.resolve("café"));
    Files.writeString(repo.resolve("café/new.txt"), "real-utf8\n");
    Files.createDirectories(repo.resolve("new_pkg/nested/deep"));
    Files.writeString(repo.resolve("new_pkg/nested/deep/file.txt"), "hi\n");
    Files.writeString(repo.resolve("existing_dir/new_file.txt"), "hi2\n");
    Files.writeString(repo.resolve("dir with space/new_file.txt"), "hi3\n");

    LocalSkycacheWorkspaceState.WorkspaceDiff diff =
        LocalSkycacheWorkspaceState.computeDiffFromBaseline(repo, baseSha, null, null);

    String cafeNewInternal =
        new String("café/new.txt".getBytes(UTF_8), java.nio.charset.StandardCharsets.ISO_8859_1);
    String cafeDirInternal =
        new String("café".getBytes(UTF_8), java.nio.charset.StandardCharsets.ISO_8859_1);
    // Untracked/gitignored .bzl beneath .bazelignore MUST stay included so explicit load() is sound!
    assertThat(diff.structuralOrUntrackedInternalPaths())
        .containsExactly(
            "generated/defs.bzl",
            cafeNewInternal,
            "new_pkg/nested/deep/file.txt",
            "existing_dir/new_file.txt",
            "dir with space/new_file.txt");
    // Batched cat-file must mark generated, café (NOT confusing it with cafÃ©!), and new_pkg/* as
    // changedStructuralDirs while NOT marking existing_dir or "dir with space".
    assertThat(diff.changedStructuralDirInternalPaths())
        .containsExactly("generated", cafeDirInternal, "new_pkg", "new_pkg/nested", "new_pkg/nested/deep");
  }

  @Test
  public void buildDefDiagnosticsEscapesUnicodeControlsDelimitersAndTruncatesCleanly() {
    String longEmojiPrefix = "\uD83D\uDE80/".repeat(100);
    String unicodeInternal =
        new String(
            "café\u0085\u2028\u2029\u202E/BUILD.bazel".getBytes(UTF_8),
            java.nio.charset.StandardCharsets.ISO_8859_1);
    String emojiInternal =
        new String(
            (longEmojiPrefix + "BUILD.bazel").getBytes(UTF_8),
            java.nio.charset.StandardCharsets.ISO_8859_1);
    LocalSkycacheWorkspaceState.WorkspaceDiff diff =
        new LocalSkycacheWorkspaceState.WorkspaceDiff(
            com.google.common.collect.ImmutableSet.of(
                "dir\nwith,brackets[1]/BUILD", unicodeInternal, emojiInternal),
            com.google.common.collect.ImmutableSet.of("rbe/rules.bzl"),
            com.google.common.collect.ImmutableSet.of(),
            "fp");
    String summary = LocalSkycacheServicesSupplier.summarizeBuildDefChanges(diff);
    assertThat(summary).doesNotContain("\n");
    assertThat(summary).doesNotContain("\u0085");
    assertThat(summary).doesNotContain("\u2028");
    assertThat(summary).doesNotContain("\u2029");
    assertThat(summary).doesNotContain("\u202E");
    assertThat(summary).contains("café\\u0085\\u2028\\u2029\\u202e/BUILD.bazel");
    assertThat(summary).contains("dir\\nwith\\,brackets\\[1\\]/BUILD");
    assertThat(summary.length())
        .isAtMost(LocalSkycacheServicesSupplier.MAX_BUILD_DEF_SUMMARY_CHARS);
    // Verify zero unpaired UTF-16 surrogates even after truncating inside supplementary code points.
    for (int i = 0; i < summary.length(); i++) {
      char c = summary.charAt(i);
      if (Character.isHighSurrogate(c)) {
        assertThat(i + 1).isLessThan(summary.length());
        assertThat(Character.isLowSurrogate(summary.charAt(i + 1))).isTrue();
        i++;
      } else {
        assertThat(Character.isLowSurrogate(c)).isFalse();
      }
    }
  }

  private static byte[] randomBytes(int length, int alphabet) {
    var random = new Random(length);
    byte[] bytes = new byte[length];
    for (int i = 0; i < length; i++) {
      bytes[i] = (byte) random.nextInt(alphabet);
    }
    return bytes;
  }

  @Test
  public void unverifiedPrefix_isTheStartOfTheValue() throws Exception {
    Path storeDir = tempFolder.newFolder("prefix").toPath();
    var values = new LinkedHashMap<String, byte[]>();
    // An alphabet of 4 compresses. An alphabet of 256 gives raw blocks.
    for (int alphabet : new int[] {4, 256}) {
      for (int length : new int[] {0, 1, 511, 512, 513, 60_000, 131_072, 131_073, 3_000_000}) {
        values.put(alphabet + "/" + length, randomBytes(length, alphabet));
      }
    }
    try (var writer = new LocalDiskFingerprintValueStore(storeDir)) {
      for (var entry : values.entrySet()) {
        var unused = writer.put(key(entry.getKey()), entry.getValue()).get();
      }
      writer.flushAllSegments();
    }

    // The second store reads the same pack through the read-only base layer.
    Path localDir = tempFolder.newFolder("prefix-local").toPath();
    try (var direct = new LocalDiskFingerprintValueStore(storeDir);
        var layered = LocalDiskFingerprintValueStore.openLayered(storeDir, localDir)) {
      for (var store : ImmutableList.of(direct, layered)) {
        for (var entry : values.entrySet()) {
          byte[] rawKey = key(entry.getKey()).toBytes();
          byte[] value = entry.getValue();
          for (int maxBytes : new int[] {1, 512, 200_000}) {
            assertThat(store.getUnverifiedPrefixOrNull(rawKey, maxBytes))
                .isEqualTo(Arrays.copyOf(value, Math.min(maxBytes, value.length)));
          }
          assertThat(store.getRawBytesAfterPrefixOrNull(rawKey)).isEqualTo(value);
        }
        assertThat(store.getUnverifiedPrefixOrNull(key("absent").toBytes(), 512)).isNull();
      }
    }
  }

  @Test
  public void unverifiedPrefix_ofLargeValue_decodesOneFrameBlock() throws Exception {
    Path storeDir = tempFolder.newFolder("prefix-cost").toPath();
    byte[] value = randomBytes(3_000_000, /* alphabet= */ 4);
    byte[] rawKey = key("large").toBytes();
    try (var writer = new LocalDiskFingerprintValueStore(storeDir)) {
      var unused = writer.put(key("large"), value).get();
      writer.flushAllSegments();
    }
    try (var store = new LocalDiskFingerprintValueStore(storeDir)) {
      assertThat(store.getUnverifiedPrefixOrNull(rawKey, 512)).hasLength(512);
      assertThat(store.decompressedBytesForTesting()).isAtMost(128 * 1024);
      assertThat(store.getStats().valueBytesReceived()).isEqualTo(512);
      assertThat(store.getStats().entriesFound()).isEqualTo(1);

      assertThat(store.getRawBytesAfterPrefixOrNull(rawKey)).isEqualTo(value);
      assertThat(store.decompressedBytesForTesting()).isAtLeast(value.length);
      assertThat(store.getStats().entriesFound()).isEqualTo(1);
    }
  }

  private static String runGitChecked(Path dir, String... args) throws Exception {
    List<String> cmd = new ArrayList<>();
    cmd.add("git");
    cmd.add("-C");
    cmd.add(dir.toString());
    cmd.addAll(java.util.Arrays.asList(args));
    Process p = new ProcessBuilder(cmd).redirectErrorStream(true).start();
    String out = new String(p.getInputStream().readAllBytes(), UTF_8);
    int rc = p.waitFor();
    assertThat(rc).isEqualTo(0);
    return out;
  }

  private static void writeRawZstdSegment(
      Path dest, KeyBytesProvider key, byte[] storedBytes, int declaredRawLen) throws IOException {
    LocalDiskFingerprintValueStore.Key128 k128 =
        LocalDiskFingerprintValueStore.Key128.of(key.toBytes());
    int blockTableBytes = LocalDiskFingerprintValueStore.BLOCK_ENTRY_BYTES;
    int prefixBytes = LocalDiskFingerprintValueStore.PREFIX_DIR_BYTES;
    int indexBytes = LocalDiskFingerprintValueStore.INDEX_ENTRY_BYTES;
    int metaLen = blockTableBytes + prefixBytes + indexBytes;
    byte[] metaAndFooter = new byte[metaLen + LocalDiskFingerprintValueStore.FOOTER_BYTES];
    ByteBuffer buf = ByteBuffer.wrap(metaAndFooter);

    buf.putLong(0L); // fileOffset
    buf.putInt(storedBytes.length); // storedLen
    buf.putInt(declaredRawLen); // rawLen
    buf.putInt(0); // rawCrc32
    buf.putInt(LocalDiskFingerprintValueStore.BLOCK_FLAG_ZSTD); // flags

    int topByte = k128.topByte();
    for (int i = 0; i < LocalDiskFingerprintValueStore.PREFIX_DIR_ENTRIES; i++) {
      buf.putInt(i <= topByte ? 0 : 1);
    }

    buf.putLong(k128.hi);
    buf.putLong(k128.lo);
    buf.putInt(0); // blockIdx
    buf.putInt(0); // offsetInBlock
    buf.putInt(declaredRawLen | (k128.native16 ? 0 : LocalDiskFingerprintValueStore.KEY_HASHED_FLAG));
    buf.putInt(0); // valCrc32

    int metaCrc = LocalDiskFingerprintValueStore.computeCrc32(metaAndFooter, 0, metaLen);
    buf.putLong(storedBytes.length);
    buf.putInt(1);
    buf.putInt(1);
    buf.putInt(metaCrc);
    buf.putInt(0);
    buf.putInt(SEGMENT_MAGIC);
    buf.putInt(LocalDiskFingerprintValueStore.computeCrc32(metaAndFooter, metaLen, 28));

    ByteBuffer file = ByteBuffer.allocate(storedBytes.length + metaAndFooter.length);
    file.put(storedBytes);
    file.put(metaAndFooter);
    Files.write(dest, file.array());
  }

  private static String publishManifestWithLiveKeys(
      LocalDiskFingerprintValueStore store,
      LocalSkycacheMetadataStore meta,
      String snap,
      String commit,
      String extHash,
      String cfgHash,
      ImmutableList<String> targets)
      throws Exception {
    java.util.concurrent.atomic.AtomicReference<String> publishedId =
        new java.util.concurrent.atomic.AtomicReference<>();
    meta.setCurrentUploadContext(
        new UploadContext(
            snap,
            commit,
            "",
            extHash,
            true,
            "",
            "",
            ImmutableList::of,
            () -> {
              store.flushAllSegments();
              return true;
            },
            store::acquireExclusiveStoreLock,
            manifestFileId -> {
              store.writeLiveKeysFile(manifestFileId);
              publishedId.set(manifestFileId);
            },
            null,
            ImmutableSortedMap.of()));
    assertThat(
            meta.addTopLevelTargets(
                "inv-" + commit + "-" + cfgHash + "-" + String.join(",", targets),
                LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snap),
                cfgHash,
                false,
                "bazel-10",
                targets,
                ImmutableList.of()))
        .isTrue();
    return publishedId.get();
  }

  private static byte[] hexBytes(String hex) {
    byte[] out = new byte[hex.length() / 2];
    for (int i = 0; i < out.length; i++) {
      out[i] = (byte) Integer.parseInt(hex.substring(i * 2, i * 2 + 2), 16);
    }
    return out;
  }

  private static void publishManifest(
      LocalSkycacheMetadataStore meta, String snap, String commit, String extHash, String cfgHash)
      throws Exception {
    meta.setCurrentUploadContext(new UploadContext(snap, commit, "", extHash, true, "", () -> true));
    assertThat(
            meta.addTopLevelTargets(
                "inv-" + commit + "-" + cfgHash,
                LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snap),
                cfgHash,
                false,
                "bazel-10",
                ImmutableList.of("//..."),
                ImmutableList.of()))
        .isTrue();
  }

  private static KeyBytesProvider rawKey(byte[] bytes) {
    return new KeyBytesProvider() {
      @Override
      public byte[] toBytes() {
        return bytes;
      }

      @Override
      public byte[] concat(byte[] suffix) {
        byte[] out = new byte[bytes.length + suffix.length];
        System.arraycopy(bytes, 0, out, 0, bytes.length);
        System.arraycopy(suffix, 0, out, bytes.length, suffix.length);
        return out;
      }
    };
  }

  private static void setReadOnlyRecursive(Path root, boolean readOnly) throws IOException {
    Set<PosixFilePermission> dirPerms =
        PosixFilePermissions.fromString(readOnly ? "r-xr-xr-x" : "rwxr-xr-x");
    Set<PosixFilePermission> filePerms =
        PosixFilePermissions.fromString(readOnly ? "r--r--r--" : "rw-r--r--");
    List<Path> paths;
    try (Stream<Path> walk = Files.walk(root)) {
      paths = walk.toList();
    }
    if (readOnly) {
      // Lock children before parent directories.
      for (int i = paths.size() - 1; i >= 0; i--) {
        Path p = paths.get(i);
        Files.setPosixFilePermissions(p, Files.isDirectory(p) ? dirPerms : filePerms);
      }
    } else {
      // Unlock parent directories before children.
      for (Path p : paths) {
        Files.setPosixFilePermissions(p, Files.isDirectory(p) ? dirPerms : filePerms);
      }
    }
  }

  private static KeyBytesProvider key(String text) {
    byte[] bytes = text.getBytes(UTF_8);
    return new KeyBytesProvider() {
      @Override
      public byte[] toBytes() {
        return bytes;
      }

      @Override
      public byte[] concat(byte[] suffix) {
        byte[] out = new byte[bytes.length + suffix.length];
        System.arraycopy(bytes, 0, out, 0, bytes.length);
        System.arraycopy(suffix, 0, out, bytes.length, suffix.length);
        return out;
      }
    };
  }

  private static void writeRawSegment(
      Path dest,
      KeyBytesProvider key,
      byte[] payload,
      long declaredOffset,
      int declaredLen,
      boolean corruptIndexCrc)
      throws IOException {
    LocalDiskFingerprintValueStore.Key128 k128 =
        LocalDiskFingerprintValueStore.Key128.of(key.toBytes());
    CRC32 payloadCrc = new CRC32();
    payloadCrc.update(payload);

    int blockTableBytes = LocalDiskFingerprintValueStore.BLOCK_ENTRY_BYTES;
    int prefixBytes = LocalDiskFingerprintValueStore.PREFIX_DIR_BYTES;
    int indexBytes = LocalDiskFingerprintValueStore.INDEX_ENTRY_BYTES;
    int metaLen = blockTableBytes + prefixBytes + indexBytes;
    byte[] metaAndFooter = new byte[metaLen + LocalDiskFingerprintValueStore.FOOTER_BYTES];
    ByteBuffer buf = ByteBuffer.wrap(metaAndFooter);

    // Block table (1 raw block).
    buf.putLong(0L); // fileOffset
    buf.putInt(payload.length); // storedLen
    buf.putInt(payload.length); // rawLen
    buf.putInt((int) payloadCrc.getValue()); // rawCrc32
    buf.putInt(LocalDiskFingerprintValueStore.BLOCK_FLAG_RAW); // flags

    // Prefix directory (257 ints).
    int topByte = k128.topByte();
    for (int i = 0; i < LocalDiskFingerprintValueStore.PREFIX_DIR_ENTRIES; i++) {
      buf.putInt(i <= topByte ? 0 : 1);
    }

    // Index entry (32 bytes, with key domain bit in bit 31 of valLen).
    buf.putLong(k128.hi);
    buf.putLong(k128.lo);
    buf.putInt(0); // blockIdx
    buf.putInt((int) declaredOffset); // offsetInBlock
    int lenField =
        declaredLen < 0
            ? declaredLen
            : (declaredLen | (k128.native16 ? 0 : LocalDiskFingerprintValueStore.KEY_HASHED_FLAG));
    buf.putInt(lenField); // valLenAndDomain
    buf.putInt((int) payloadCrc.getValue());

    int metaCrc = LocalDiskFingerprintValueStore.computeCrc32(metaAndFooter, 0, metaLen);
    if (corruptIndexCrc) {
      metaCrc ^= 0xFF;
    }
    buf.putLong(payload.length); // blockTableOffset
    buf.putInt(1); // blockCount
    buf.putInt(1); // entryCount
    buf.putInt(metaCrc);
    buf.putInt(0); // formatFlags
    buf.putInt(SEGMENT_MAGIC);
    int footerCrc = LocalDiskFingerprintValueStore.computeCrc32(metaAndFooter, metaLen, 28);
    buf.putInt(footerCrc);

    ByteBuffer file = ByteBuffer.allocate(payload.length + metaAndFooter.length);
    file.put(payload);
    file.put(metaAndFooter);
    Files.write(dest, file.array());
  }
}
