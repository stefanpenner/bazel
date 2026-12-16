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
import java.util.concurrent.ExecutionException;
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
