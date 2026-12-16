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
import java.util.List;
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
    Path truncated = chunksDir.resolve("seg-0001.pack");
    Files.write(truncated, new byte[] {1, 2, 3, 4});
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(cacheDir));
    Files.delete(truncated);

    // 2. Corrupt index CRC32 throws IOException.
    Path badCrc = chunksDir.resolve("seg-0002.pack");
    writeRawSegment(badCrc, key("k"), "abc".getBytes(UTF_8), 0L, 3, /* corruptIndexCrc= */ true);
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(cacheDir));
    Files.delete(badCrc);

    // 3. Negative valLen in valid-CRC index throws IOException (not NegativeArraySizeException).
    Path negLen = chunksDir.resolve("seg-0003.pack");
    writeRawSegment(negLen, key("k"), "abc".getBytes(UTF_8), 0L, -5, /* corruptIndexCrc= */ false);
    assertThrows(IOException.class, () -> new LocalDiskFingerprintValueStore(cacheDir));
    Files.delete(negLen);

    // 4. Out-of-bounds offset/length throws IOException (not OOM or IllegalArgumentException).
    Path oob = chunksDir.resolve("seg-0004.pack");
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
      try (Stream<Path> srcSegs = Files.list(segSrcDir.resolve("v5/chunks"))) {
        Path externalSeg = srcSegs.findFirst().orElseThrow();
        Files.copy(externalSeg, cacheDir3.resolve("v5/chunks").resolve(externalSeg.getFileName()));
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
    Files.writeString(metaDir.resolve("bad-unicode.manifest"), "formatVersion=2\nk=\\u" + "ZZZZ\n");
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
    Files.writeString(metaDir.resolve("truncated.manifest"), "formatVersion=2\n");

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
      assertThat(Files.exists(emptyBaseDir.resolve("v5"))).isFalse();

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
        // Reading base invalidation namespace must NOT create an empty dir in localDir/v5/inv.
        assertThat(Files.exists(localDir.resolve("v5/inv").resolve(snap))).isFalse();

        // 2. Writing an identical entry already present in baseDir deduplicates (no write to local).
        assertThat(layered.put(baseKey, baseVal).get()).isFalse();
        layered.flushAllSegments();
        try (Stream<Path> localSegs = Files.list(localDir.resolve("v5/chunks"))) {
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
    Path baseRoot = tempFolder.newFolder("meta_base").toPath().resolve("v5");
    Path localRoot = tempFolder.newFolder("meta_local").toPath().resolve("v5");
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
        () -> LocalDiskFingerprintValueStore.openLayered(baseDir.resolve("v5"), baseDir));

    // 2. Symlinked local/v5 -> base/v5 rejected before any writes.
    Path symLocal1 = tempFolder.newFolder("iso_sym1").toPath();
    Files.createSymbolicLink(symLocal1.resolve("v5"), baseDir.resolve("v5"));
    assertThrows(
        IOException.class, () -> LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal1));

    // 3. Symlinked local/v5/tmp -> base/v5/tmp rejected.
    Path symLocal2 = tempFolder.newFolder("iso_sym2").toPath();
    Files.createDirectories(symLocal2.resolve("v5"));
    Files.createSymbolicLink(symLocal2.resolve("v5/tmp"), baseDir.resolve("v5/tmp"));
    assertThrows(
        IOException.class, () -> LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal2));

    // 4. Symlinked local/v5/metadata -> base/v5/metadata rejected by metadata store.
    Path symLocal3 = tempFolder.newFolder("iso_sym3").toPath();
    try (LocalDiskFingerprintValueStore localStore =
        LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal3)) {
      Files.createSymbolicLink(
          localStore.getV2Root().resolve("metadata"), baseDir.resolve("v5/metadata"));
      assertThrows(
          IOException.class,
          () ->
              new LocalSkycacheMetadataStore(
                  localStore.getV2Root(), localStore.getCanonicalCacheDir(), baseDir));

      // 5. Snapshot-scoped symlink local/v5/inv/<snap> -> base/v5/inv rejected BEFORE staging!
      String snap = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
      Files.createSymbolicLink(
          localStore.getV2Root().resolve("inv").resolve(snap), baseDir.resolve("v5/inv"));
      FingerprintValueStore inv = localStore.scopedInvalidationStore(snap, false);
      ExecutionException symPutEx =
          assertThrows(
              ExecutionException.class,
              () -> inv.put(key("inv-sym"), "payload".getBytes(UTF_8)).get());
      assertThat(symPutEx).hasCauseThat().isInstanceOf(IOException.class);
      localStore.abortAllStaging();

      // 6. Post-open symlink replacement of local/v5/chunks -> base/v5/chunks rejected on
      // validateWritableDirectories() and flush.
      Path chunksPath = localStore.getV2Root().resolve("chunks");
      Files.delete(chunksPath);
      Files.createSymbolicLink(chunksPath, baseDir.resolve("v5/chunks"));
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
      Files.delete(rollbackBase.resolve("v5/chunks").resolve(seg2));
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
    Files.delete(legacyBase.resolve("v5").resolve(LocalDiskFingerprintValueStore.STORE_ID_FILENAME));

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
      try (Stream<Path> localSegs = Files.list(localDir.resolve("v5/chunks"))) {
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
    try (Stream<Path> segs = Files.list(cacheDir.resolve("v5/chunks"))) {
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
      try (Stream<Path> segs = Files.list(cacheDir.resolve("v5/chunks"))) {
        assertThat(segs.toList()).hasSize(1);
      }
      assertThat(Files.exists(cacheDir.resolve("v5/inv").resolve(snap1))).isFalse();
      assertThat(Files.exists(cacheDir.resolve("v5/inv").resolve(snap2))).isFalse();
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
      try (Stream<Path> srcSegs = Files.list(conflictSrcDir.resolve("v5/chunks"))) {
        Path externalSeg = srcSegs.findFirst().orElseThrow();
        Files.copy(
            externalSeg, conflictDir.resolve("v5/chunks").resolve(externalSeg.getFileName()));
      }
      w1.refreshChunks();
      assertThrows(IOException.class, () -> w1.compact(null, 0));
      try (Stream<Path> segs = Files.list(conflictDir.resolve("v5/chunks"))) {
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

      try (Stream<Path> srcSegs = Files.list(dupMergeSrc.resolve("v5/chunks"))) {
        Path extSeg = srcSegs.findFirst().orElseThrow();
        Files.copy(extSeg, dupMergeDir.resolve("v5/chunks").resolve(extSeg.getFileName()));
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
    Path badFrame = zstdChunks.resolve("seg-bad-zstd.pack");
    writeRawZstdSegment(badFrame, key("zk"), new byte[] {1, 2, 3, 4, 5}, /* rawLen= */ 10);
    try (LocalDiskFingerprintValueStore reader = new LocalDiskFingerprintValueStore(zstdBadDir)) {
      assertThrows(IOException.class, () -> reader.get(key("zk")));
    }
    Files.delete(badFrame);

    Path oversizedStored = zstdChunks.resolve("seg-oversized-zstd.pack");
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
      Files.writeString(unreadable, "formatVersion=2\n");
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

      // Compactor B publishes a newer baseline snap2 and prunes snap1 (deleting v5/inv/<snap1>).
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
              null));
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
      try (Stream<Path> s = Files.list(baseDir2.resolve("v5/chunks"))) {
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
    // must be caught by block/value CRC verification and never enter v5/chunks/.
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
      // Verify nothing was renamed into v5/chunks/ and staging temp was cleaned up.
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
