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

  private static final int SEGMENT_MAGIC = 0x534B5934; // "SKY4"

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

    // Case 1: Two independent writers publish different payloads -> refresh marks sticky conflict.
    try (LocalDiskFingerprintValueStore w1 = new LocalDiskFingerprintValueStore(cacheDir);
        LocalDiskFingerprintValueStore w2 = new LocalDiskFingerprintValueStore(cacheDir)) {
      assertThat(w1.put(sharedKey, "value-alpha".getBytes(UTF_8)).get()).isTrue();
      w1.flushAllSegments();

      assertThat(w2.put(sharedKey, "value-beta!".getBytes(UTF_8)).get()).isTrue();
      w2.flushAllSegments();

      w1.refreshChunks();
      assertThrows(IOException.class, () -> w1.get(sharedKey));
    }

    // Case 2: Stage -> refresh observes conflicting segment -> flush MUST keep conflict sticky.
    Path cacheDir2 = tempFolder.newFolder("cache_conflict_stage_refresh_flush").toPath();
    KeyBytesProvider raceKey = key("stage-refresh-flush-key");
    try (LocalDiskFingerprintValueStore writerA = new LocalDiskFingerprintValueStore(cacheDir2);
        LocalDiskFingerprintValueStore writerB = new LocalDiskFingerprintValueStore(cacheDir2)) {
      // writerA stages value-A (uncommitted).
      assertThat(writerA.put(raceKey, "value-A".getBytes(UTF_8)).get()).isTrue();
      // writerB publishes value-B for the same key.
      assertThat(writerB.put(raceKey, "value-B".getBytes(UTF_8)).get()).isTrue();
      writerB.flushAllSegments();
      // writerA refreshes (sees value-B) and then flushes its staged value-A -> sticky conflict!
      writerA.refreshChunks();
      writerA.flushAllSegments();
      assertThrows(IOException.class, () -> writerA.get(raceKey));

      // Fresh reader loading both segments also observes sticky conflict and rejects duplicate put.
      try (LocalDiskFingerprintValueStore reader = new LocalDiskFingerprintValueStore(cacheDir2)) {
        assertThrows(IOException.class, () -> reader.get(raceKey));
        ExecutionException putEx =
            assertThrows(
                ExecutionException.class,
                () -> reader.put(raceKey, "value-A".getBytes(UTF_8)).get());
        assertThat(putEx).hasCauseThat().isInstanceOf(IOException.class);
        assertThrows(IOException.class, () -> reader.get(raceKey));
      }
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

      // Simulate another thread being interrupted and closing the underlying FileChannel.
      store.closeFirstChunkChannelForTesting();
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
      assertThat(Files.exists(emptyBaseDir.resolve("v4"))).isFalse();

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
        // Reading base invalidation namespace must NOT create an empty dir in localDir/v4/inv.
        assertThat(Files.exists(localDir.resolve("v4/inv").resolve(snap))).isFalse();

        // 2. Writing an identical entry already present in baseDir deduplicates (no write to local).
        assertThat(layered.put(baseKey, baseVal).get()).isFalse();
        layered.flushAllSegments();
        try (Stream<Path> localSegs = Files.list(localDir.resolve("v4/chunks"))) {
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
    Path baseRoot = tempFolder.newFolder("meta_base").toPath().resolve("v4");
    Path localRoot = tempFolder.newFolder("meta_local").toPath().resolve("v4");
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
        () -> LocalDiskFingerprintValueStore.openLayered(baseDir.resolve("v4"), baseDir));

    // 2. Symlinked local/v4 -> base/v4 rejected before any writes.
    Path symLocal1 = tempFolder.newFolder("iso_sym1").toPath();
    Files.createSymbolicLink(symLocal1.resolve("v4"), baseDir.resolve("v4"));
    assertThrows(
        IOException.class, () -> LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal1));

    // 3. Symlinked local/v4/tmp -> base/v4/tmp rejected.
    Path symLocal2 = tempFolder.newFolder("iso_sym2").toPath();
    Files.createDirectories(symLocal2.resolve("v4"));
    Files.createSymbolicLink(symLocal2.resolve("v4/tmp"), baseDir.resolve("v4/tmp"));
    assertThrows(
        IOException.class, () -> LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal2));

    // 4. Symlinked local/v4/metadata -> base/v4/metadata rejected by metadata store.
    Path symLocal3 = tempFolder.newFolder("iso_sym3").toPath();
    try (LocalDiskFingerprintValueStore localStore =
        LocalDiskFingerprintValueStore.openLayered(baseDir, symLocal3)) {
      Files.createSymbolicLink(
          localStore.getV2Root().resolve("metadata"), baseDir.resolve("v4/metadata"));
      assertThrows(
          IOException.class,
          () ->
              new LocalSkycacheMetadataStore(
                  localStore.getV2Root(), localStore.getCanonicalCacheDir(), baseDir));

      // 5. Snapshot-scoped symlink local/v4/inv/<snap> -> base/v4/inv rejected BEFORE staging!
      String snap = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
      Files.createSymbolicLink(
          localStore.getV2Root().resolve("inv").resolve(snap), baseDir.resolve("v4/inv"));
      FingerprintValueStore inv = localStore.scopedInvalidationStore(snap, false);
      ExecutionException symPutEx =
          assertThrows(
              ExecutionException.class,
              () -> inv.put(key("inv-sym"), "payload".getBytes(UTF_8)).get());
      assertThat(symPutEx).hasCauseThat().isInstanceOf(IOException.class);
      localStore.abortAllStaging();

      // 6. Post-open symlink replacement of local/v4/chunks -> base/v4/chunks rejected on
      // validateWritableDirectories() and flush.
      Path chunksPath = localStore.getV2Root().resolve("chunks");
      Files.delete(chunksPath);
      Files.createSymbolicLink(chunksPath, baseDir.resolve("v4/chunks"));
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

      // Roll back seg2 in-place while preserving rollbackBase's dir inode, v4 inode, and store.id!
      Files.delete(rollbackBase.resolve("v4/chunks").resolve(seg2));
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
    Files.delete(legacyBase.resolve("v4").resolve(LocalDiskFingerprintValueStore.STORE_ID_FILENAME));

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
      try (Stream<Path> localSegs = Files.list(localDir.resolve("v4/chunks"))) {
        assertThat(localSegs.toList()).hasSize(1);
      }
    }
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
    byte[] keyDigest = Hashing.sha256().hashBytes(key.toBytes()).asBytes();
    CRC32 payloadCrc = new CRC32();
    payloadCrc.update(payload);

    int indexLen = 48;
    byte[] indexBytes = new byte[indexLen];
    ByteBuffer idx = ByteBuffer.wrap(indexBytes);
    idx.put(keyDigest);
    idx.putLong(declaredOffset);
    idx.putInt(declaredLen);
    idx.putInt((int) payloadCrc.getValue());

    CRC32 indexCrc = new CRC32();
    indexCrc.update(indexBytes);
    int crcVal = (int) indexCrc.getValue() ^ (corruptIndexCrc ? 0xFF : 0);

    ByteBuffer file = ByteBuffer.allocate(payload.length + indexLen + 20);
    file.put(payload);
    file.put(indexBytes);
    file.putLong(payload.length); // indexOffset
    file.putInt(1); // entryCount
    file.putInt(crcVal);
    file.putInt(SEGMENT_MAGIC);
    Files.write(dest, file.array());
  }
}
