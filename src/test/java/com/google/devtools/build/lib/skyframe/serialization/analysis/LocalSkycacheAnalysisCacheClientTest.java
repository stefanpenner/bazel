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
import static com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheAnalysisCacheClient.HEADER_PREFIX_BYTES;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_ANALYSIS_NODE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_EMPTY;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_EXECUTION_NODE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_FILE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_LISTING;
import static java.util.concurrent.ForkJoinPool.commonPool;

import com.google.common.collect.ImmutableList;
import com.google.common.primitives.Bytes;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeExecutorOwner;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueService;
import com.google.devtools.build.lib.skyframe.serialization.InMemoryFingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.KeyBytesProvider;
import com.google.devtools.build.lib.skyframe.serialization.PackedFingerprint;
import com.google.devtools.build.lib.skyframe.serialization.StringKey;
import com.google.devtools.build.lib.skyframe.serialization.analysis.proto.MissReason;
import com.google.devtools.build.lib.skyframe.serialization.proto.DataType;
import com.google.protobuf.ByteString;
import com.google.protobuf.CodedOutputStream;
import com.google.testing.junit.testparameterinjector.TestParameter;
import com.google.testing.junit.testparameterinjector.TestParameterInjector;
import java.io.ByteArrayOutputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Random;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.junit.runner.RunWith;

/** Checks that {@link LocalSkycacheAnalysisCacheClient} validates an entry before its payload. */
@RunWith(TestParameterInjector.class)
public final class LocalSkycacheAnalysisCacheClientTest {
  private static final int PAYLOAD_BYTES = 1 << 20;
  private static final int ZSTD_FRAME_BLOCK_BYTES = 128 * 1024;
  private static final String FILE_KEY = "AQ:dir/file";
  private static final String LISTING_KEY = "AQ;dir";
  private static final PackedFingerprint NODE_KEY = new PackedFingerprint(3, 4);
  private static final PackedFingerprint SOURCE_NODE_KEY = new PackedFingerprint(5, 6);
  private static final KeyBytesProvider ENTRY_KEY = new PackedFingerprint(1, 2);

  @Rule public final TemporaryFolder tempFolder = new TemporaryFolder();

  private final InMemoryFingerprintValueStore invalidationStore =
      new InMemoryFingerprintValueStore();
  private Path storeDir;

  private enum Entry {
    FILE(DATA_TYPE_FILE),
    LISTING(DATA_TYPE_LISTING),
    ANALYSIS_NODE(DATA_TYPE_ANALYSIS_NODE),
    EXECUTION_NODE(DATA_TYPE_EXECUTION_NODE);

    final DataType type;

    Entry(DataType type) {
      this.type = type;
    }

    /** A change that invalidates the entry. */
    String change() {
      return this == LISTING ? "dir/new_file" : "dir/file";
    }
  }

  private void putInvalidationData(KeyBytesProvider key, byte[] bytes) throws Exception {
    var unused = invalidationStore.put(key, bytes).get();
  }

  @Before
  public void writeInvalidationData() throws Exception {
    storeDir = tempFolder.newFolder("store").toPath();
    byte[] noDetails = new byte[0];
    for (String key : ImmutableList.of(FILE_KEY, LISTING_KEY, ":dir", "AQ:dir")) {
      putInvalidationData(new StringKey(key), noDetails);
    }
    putInvalidationData(NODE_KEY, nodeBytes(/* files= */ 1, /* sources= */ 0));
    putInvalidationData(SOURCE_NODE_KEY, nodeBytes(/* files= */ 0, /* sources= */ 1));
  }

  private static byte[] nodeBytes(int files, int sources) throws Exception {
    var bytes = new ByteArrayOutputStream();
    var out = CodedOutputStream.newInstance(bytes);
    out.writeInt32NoTag(0);
    out.writeInt32NoTag(files);
    out.writeInt32NoTag(0);
    out.writeInt32NoTag(0);
    out.writeInt32NoTag(sources);
    out.writeStringNoTag(FILE_KEY);
    out.flush();
    return bytes.toByteArray();
  }

  private static byte[] header(DataType type, Object key) throws Exception {
    var bytes = new ByteArrayOutputStream();
    var out = CodedOutputStream.newInstance(bytes);
    out.writeEnumNoTag(type.getNumber());
    switch (key) {
      case String s -> out.writeStringNoTag(s);
      case PackedFingerprint f -> f.writeTo(out);
      default -> {}
    }
    out.flush();
    return bytes.toByteArray();
  }

  private static byte[] header(Entry entry) throws Exception {
    return header(
        entry.type,
        switch (entry) {
          case FILE -> FILE_KEY;
          case LISTING -> LISTING_KEY;
          case ANALYSIS_NODE, EXECUTION_NODE -> NODE_KEY;
        });
  }

  /** Compressible payloads have a zstd block, random payloads have a raw block. */
  private static byte[] payload(boolean compressible) {
    byte[] payload = new byte[PAYLOAD_BYTES];
    var random = new Random(1);
    if (compressible) {
      for (int i = 0; i < payload.length; i++) {
        payload[i] = (byte) ('a' + random.nextInt(4));
      }
    } else {
      random.nextBytes(payload);
    }
    return payload;
  }

  private LocalDiskFingerprintValueStore storeWith(byte[] header, byte[] payload)
      throws Exception {
    try (var writer = new LocalDiskFingerprintValueStore(storeDir)) {
      var unused =
          writer.put(ENTRY_KEY, Bytes.concat(header, payload)).get();
      writer.flushAllSegments();
    }
    return new LocalDiskFingerprintValueStore(storeDir);
  }

  private LookupResult lookup(LocalDiskFingerprintValueStore store, String... changes)
      throws Exception {
    return new LocalSkycacheAnalysisCacheClient(
            store,
            invalidationStore,
            new SafeExecutorOwner(commonPool()),
            FingerprintValueService.NONPROD_FINGERPRINTER,
            new VersionedChanges(ImmutableList.copyOf(changes)),
            /* selectedBaseline= */ null)
        .lookup(ByteString.copyFrom(ENTRY_KEY.toBytes()))
        .get();
  }

  private static LookupResult miss(MissReason reason) {
    return LookupResult.forMiss(reason);
  }

  @Test
  public void invalidatedEntry_readsOnlyThePrefix(
      @TestParameter Entry entry, @TestParameter boolean compressible) throws Exception {
    try (var store = storeWith(header(entry), payload(compressible))) {
      assertThat(lookup(store, entry.change()))
          .isSameInstanceAs(miss(MissReason.MISS_REASON_INVALIDATED));

      assertThat(store.getStats().valueBytesReceived()).isAtMost(HEADER_PREFIX_BYTES);
      assertThat(store.getStats().entriesFound()).isEqualTo(1);
      assertThat(store.decompressedBytesForTesting())
          .isEqualTo(compressible ? ZSTD_FRAME_BLOCK_BYTES : 0);
    }
  }

  @Test
  public void validEntry_isTheSameHitWithAndWithoutChanges(
      @TestParameter Entry entry, @TestParameter boolean compressible) throws Exception {
    byte[] payload = payload(compressible);
    try (var store = storeWith(header(entry), payload)) {
      LookupResult unchanged = lookup(store);
      assertThat(unchanged.value()).isEqualTo(ByteString.copyFrom(payload));
      assertThat(store.getStats().entriesFound()).isEqualTo(1);

      assertThat(lookup(store, "unrelated/file")).isEqualTo(unchanged);
      assertThat(store.getStats().entriesFound()).isEqualTo(2);
      assertThat(store.getStats().entriesNotFound()).isEqualTo(0);
    }
  }

  @Test
  public void sourceChange_invalidatesOnlyExecutionNodes() throws Exception {
    byte[] payload = payload(/* compressible= */ true);
    try (var store = storeWith(header(DATA_TYPE_ANALYSIS_NODE, SOURCE_NODE_KEY), payload)) {
      assertThat(lookup(store, "dir/file").value()).isEqualTo(ByteString.copyFrom(payload));
    }
    storeDir = tempFolder.newFolder("execution").toPath();
    try (var store = storeWith(header(DATA_TYPE_EXECUTION_NODE, SOURCE_NODE_KEY), payload)) {
      assertThat(lookup(store, "dir/file"))
          .isSameInstanceAs(miss(MissReason.MISS_REASON_INVALIDATED));
    }
  }

  @Test
  public void entryWithoutInvalidationData_isAHit() throws Exception {
    byte[] payload = payload(/* compressible= */ true);
    try (var store = storeWith(header(DATA_TYPE_EMPTY, 0), payload)) {
      assertThat(lookup(store, "dir/file").value()).isEqualTo(ByteString.copyFrom(payload));
    }
  }

  @Test
  public void headerLongerThanThePrefix_isValidated() throws Exception {
    String name = "n".repeat(2 * HEADER_PREFIX_BYTES);
    String key = "AQ:" + name;
    putInvalidationData(
        FingerprintValueService.NONPROD_FINGERPRINTER.fingerprint(
            ByteString.copyFromUtf8(key).toByteArray()),
        new byte[0]);
    byte[] payload = payload(/* compressible= */ true);
    try (var store = storeWith(header(DATA_TYPE_FILE, key), payload)) {
      assertThat(lookup(store, "unrelated/file").value()).isEqualTo(ByteString.copyFrom(payload));
      assertThat(lookup(store, name)).isSameInstanceAs(miss(MissReason.MISS_REASON_INVALIDATED));
      assertThat(lookup(store).value()).isEqualTo(ByteString.copyFrom(payload));
    }
  }

  /** The prefix read has no value CRC32, so the full read of a hit must still find the damage. */
  @Test
  public void damagedPayload_isNeverAHit() throws Exception {
    storeWith(header(Entry.FILE), payload(/* compressible= */ false)).close();
    Path pack;
    try (var files = Files.walk(storeDir)) {
      pack = files.filter(f -> f.toString().endsWith(".pack")).findFirst().orElseThrow();
    }
    byte[] bytes = Files.readAllBytes(pack);
    bytes[PAYLOAD_BYTES / 2] ^= 1;
    Files.delete(pack);
    Files.write(pack, bytes);

    try (var store = new LocalDiskFingerprintValueStore(storeDir)) {
      assertThat(lookup(store, "unrelated/file"))
          .isSameInstanceAs(miss(MissReason.MISS_REASON_INFRA_FAILURE));
      assertThat(lookup(store)).isSameInstanceAs(miss(MissReason.MISS_REASON_INFRA_FAILURE));
    }
  }

  @Test
  public void absentEntry_isOneRequest() throws Exception {
    try (var store = new LocalDiskFingerprintValueStore(storeDir)) {
      assertThat(lookup(store, "dir/file"))
          .isSameInstanceAs(miss(MissReason.MISS_REASON_SKYVALUE_MISS));
      assertThat(store.getStats().entriesNotFound()).isEqualTo(1);
      assertThat(store.getStats().entriesFound()).isEqualTo(0);
    }
  }
}
