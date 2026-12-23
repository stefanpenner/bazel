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

import static com.google.common.util.concurrent.Futures.immediateFuture;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_ANALYSIS_NODE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_EMPTY;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_EXECUTION_NODE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_FILE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_LISTING;

import com.google.common.collect.ImmutableList;
import com.google.common.util.concurrent.ListenableFuture;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeExecutor;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeFutures;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.Fingerprinter;
import com.google.devtools.build.lib.skyframe.serialization.PackedFingerprint;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileDependencyDeserializer.FileDependenciesOrFuture;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileDependencyDeserializer.FutureFileDependencies;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileDependencyDeserializer.FutureListingDependencies;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileDependencyDeserializer.FutureNestedDependencies;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileDependencyDeserializer.ListingDependenciesOrFuture;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileDependencyDeserializer.NestedDependenciesOrFuture;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileOpMatchResultTypes.FileOpMatchResult;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileOpMatchResultTypes.FileOpMatchResultOrFuture;
import com.google.devtools.build.lib.skyframe.serialization.analysis.FileOpMatchResultTypes.FutureFileOpMatchResult;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.BaselineRecord;
import com.google.devtools.build.lib.skyframe.serialization.analysis.NestedMatchResultTypes.AnalysisAndSourceMatch;
import com.google.devtools.build.lib.skyframe.serialization.analysis.NestedMatchResultTypes.AnalysisMatch;
import com.google.devtools.build.lib.skyframe.serialization.analysis.NestedMatchResultTypes.FutureNestedMatchResult;
import com.google.devtools.build.lib.skyframe.serialization.analysis.NestedMatchResultTypes.NestedMatchResult;
import com.google.devtools.build.lib.skyframe.serialization.analysis.NestedMatchResultTypes.NestedMatchResultOrFuture;
import com.google.devtools.build.lib.skyframe.serialization.analysis.NestedMatchResultTypes.SourceMatch;
import com.google.devtools.build.lib.skyframe.serialization.analysis.proto.MissReason;
import com.google.devtools.build.lib.skyframe.serialization.analysis.proto.TopLevelTargetsMatchStatus;
import com.google.devtools.build.lib.skyframe.serialization.proto.DataType;
import com.google.protobuf.ByteString;
import com.google.protobuf.CodedInputStream;
import java.io.IOException;
import java.util.Arrays;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;
import javax.annotation.Nullable;

/**
 * Format-v2 Local/shared OSS implementation of {@link RemoteAnalysisCacheClient}.
 *
 * <p>Reads invalidation DAG records exclusively from the snapshot-scoped invalidation store
 * ({@code v2/inv/<snapshotDigest>/}) matching {@code selectedBaseline} (fixing C1), and verifies
 * metadata against the exact selected baseline (fixing M1).
 *
 * <p>When the workspace has changes, a lookup validates the invalidation header before it reads the
 * payload. An invalidated entry then costs one short prefix read.
 */
final class LocalSkycacheAnalysisCacheClient implements RemoteAnalysisCacheClient {

  private static final int VALIDITY_HORIZON = 0;

  /** Holds the invalidation header of almost every entry. A longer header needs a full read. */
  static final int HEADER_PREFIX_BYTES = 512;

  private final LocalDiskFingerprintValueStore rootStore;
  private final FingerprintValueStore snapshotInvalidationStore;
  private final FileDependencyDeserializer deserializer;
  private final VersionedChangesValidator validator;
  @Nullable private final BaselineRecord selectedBaseline;
  private final SafeExecutor executor;
  private final boolean hasNoWorkspaceChanges;

  private final AtomicLong bytesSent = new AtomicLong();
  private final AtomicLong bytesReceived = new AtomicLong();
  private final AtomicLong requestsSent = new AtomicLong();
  private final AtomicReference<TopLevelTargetsMatchStatus> lastMatchStatus =
      new AtomicReference<>(TopLevelTargetsMatchStatus.MATCH_STATUS_UNSPECIFIED);

  LocalSkycacheAnalysisCacheClient(
      LocalDiskFingerprintValueStore rootStore,
      FingerprintValueStore snapshotInvalidationStore,
      SafeExecutor executor,
      Fingerprinter fingerprinter,
      VersionedChanges versionedChanges,
      @Nullable BaselineRecord selectedBaseline) {
    this.rootStore = rootStore;
    this.snapshotInvalidationStore = snapshotInvalidationStore;
    this.deserializer = new FileDependencyDeserializer(executor, fingerprinter);
    this.validator = new VersionedChangesValidator(executor, versionedChanges);
    this.selectedBaseline = selectedBaseline;
    this.executor = executor;
    this.hasNoWorkspaceChanges = versionedChanges.isEmpty();
  }

  @Override
  public ListenableFuture<LookupResult> lookup(ByteString key) {
    requestsSent.incrementAndGet();
    bytesSent.addAndGet(key.size());
    return SafeFutures.submitAsync(() -> doLookup(key), executor);
  }

  private ListenableFuture<LookupResult> doLookup(ByteString key) {
    byte[] rawKey = key.toByteArray();
    try {
      byte[] start =
          hasNoWorkspaceChanges
              ? rootStore.getRawBytesOrNull(rawKey)
              : rootStore.getUnverifiedPrefixOrNull(rawKey, HEADER_PREFIX_BYTES);
      if (start == null || start.length == 0) {
        return immediateFuture(LookupResult.forMiss(MissReason.MISS_REASON_SKYVALUE_MISS));
      }
      Header header;
      try {
        header = Header.parse(start);
      } catch (IOException e) {
        if (hasNoWorkspaceChanges || start.length < HEADER_PREFIX_BYTES) {
          throw e;
        }
        // The key is a path without a length limit, so the prefix can end inside the header.
        start = rootStore.getRawBytesAfterPrefixOrNull(rawKey);
        if (start == null) {
          throw e;
        }
        header = Header.parse(start);
      }
      if (hasNoWorkspaceChanges) {
        return immediateFuture(recordHit(start, header));
      }
      var entry = new UnreadEntry(rawKey, header, Arrays.copyOf(start, header.length()));
      return switch (header.type()) {
        case DATA_TYPE_FILE -> validateFile(entry);
        case DATA_TYPE_LISTING -> validateListing(entry);
        case DATA_TYPE_ANALYSIS_NODE, DATA_TYPE_EXECUTION_NODE -> validateNested(entry);
        default -> immediateFuture(readValidated(entry));
      };
    } catch (IOException e) {
      return immediateFuture(LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE));
    }
  }

  /**
   * The start of an entry, which names its invalidation data.
   *
   * @param fileOrListingKey set only for file and listing entries
   * @param nestedKey set only for analysis and execution nodes
   * @param length the offset of the payload
   */
  private record Header(
      DataType type,
      @Nullable String fileOrListingKey,
      @Nullable PackedFingerprint nestedKey,
      int length) {

    static Header parse(byte[] entry) throws IOException {
      CodedInputStream codedIn = CodedInputStream.newInstance(entry);
      DataType type = DataType.forNumber(codedIn.readEnum());
      String fileOrListingKey = null;
      PackedFingerprint nestedKey = null;
      switch (type) {
        case DATA_TYPE_EMPTY -> {}
        case DATA_TYPE_FILE, DATA_TYPE_LISTING -> fileOrListingKey = codedIn.readString();
        case DATA_TYPE_ANALYSIS_NODE, DATA_TYPE_EXECUTION_NODE ->
            nestedKey = PackedFingerprint.readFrom(codedIn);
        case null, default -> throw new IOException("Unsupported invalidation data type " + type);
      }
      return new Header(type, fileOrListingKey, nestedKey, codedIn.getTotalBytesRead());
    }
  }

  /** An entry of which only the header was read. */
  private record UnreadEntry(byte[] rawKey, Header header, byte[] headerBytes) {}

  private ListenableFuture<LookupResult> validateFile(UnreadEntry entry) {
    FileDependenciesOrFuture depsOrFuture =
        deserializer.getFileDependencies(
            entry.header().fileOrListingKey(), snapshotInvalidationStore);
    return switch (depsOrFuture) {
      case FileDependencies deps ->
          evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), entry);
      case FutureFileDependencies future ->
          SafeFutures.transformAsync(
              future,
              deps -> evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), entry),
              executor);
    };
  }

  private ListenableFuture<LookupResult> validateListing(UnreadEntry entry) {
    ListingDependenciesOrFuture depsOrFuture =
        deserializer.getListingDependencies(
            entry.header().fileOrListingKey(), snapshotInvalidationStore);
    return switch (depsOrFuture) {
      case ListingDependencies deps ->
          evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), entry);
      case FutureListingDependencies future ->
          SafeFutures.transformAsync(
              future,
              deps -> evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), entry),
              executor);
    };
  }

  private ListenableFuture<LookupResult> evaluateFileOpMatch(
      FileOpMatchResultOrFuture matchOrFuture, UnreadEntry entry) {
    return switch (matchOrFuture) {
      case FileOpMatchResult result -> immediateFuture(toLookupResult(result, entry));
      case FutureFileOpMatchResult future ->
          SafeFutures.transform(future, result -> toLookupResult(result, entry), executor);
    };
  }

  private LookupResult toLookupResult(FileOpMatchResult result, UnreadEntry entry) {
    return result instanceof NoMatch
        ? readValidated(entry)
        : LookupResult.forMiss(MissReason.MISS_REASON_INVALIDATED);
  }

  private ListenableFuture<LookupResult> validateNested(UnreadEntry entry) {
    NestedDependenciesOrFuture depsOrFuture =
        deserializer.getNestedDependencies(entry.header().nestedKey(), snapshotInvalidationStore);
    return switch (depsOrFuture) {
      case NestedDependencies deps ->
          evaluateNestedMatch(validator.matches(deps, VALIDITY_HORIZON), entry);
      case FutureNestedDependencies future ->
          SafeFutures.transformAsync(
              future,
              deps -> evaluateNestedMatch(validator.matches(deps, VALIDITY_HORIZON), entry),
              executor);
    };
  }

  private ListenableFuture<LookupResult> evaluateNestedMatch(
      NestedMatchResultOrFuture matchOrFuture, UnreadEntry entry) {
    return switch (matchOrFuture) {
      case NestedMatchResult result -> immediateFuture(toNestedLookupResult(result, entry));
      case FutureNestedMatchResult future ->
          SafeFutures.transform(future, result -> toNestedLookupResult(result, entry), executor);
    };
  }

  private LookupResult toNestedLookupResult(NestedMatchResult result, UnreadEntry entry) {
    return switch (result) {
      case NoMatch _ -> readValidated(entry);
      case SourceMatch _ ->
          entry.header().type() == DATA_TYPE_ANALYSIS_NODE
              ? readValidated(entry)
              : LookupResult.forMiss(MissReason.MISS_REASON_INVALIDATED);
      case AnalysisMatch _, AnalysisAndSourceMatch _, AlwaysMatch _ ->
          LookupResult.forMiss(MissReason.MISS_REASON_INVALIDATED);
    };
  }

  /**
   * Reads an entry whose invalidation data matched no change.
   *
   * <p>The full read has the CRC32 and conflict checks that the prefix read has not. The header must
   * be the one that was validated, or the hit would rest on the wrong invalidation data.
   */
  private LookupResult readValidated(UnreadEntry entry) {
    byte[] rawEntry;
    try {
      rawEntry = rootStore.getRawBytesAfterPrefixOrNull(entry.rawKey());
    } catch (IOException e) {
      return LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE);
    }
    int length = entry.header().length();
    if (rawEntry == null
        || rawEntry.length < length
        || !Arrays.equals(rawEntry, 0, length, entry.headerBytes(), 0, length)) {
      return LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE);
    }
    return recordHit(rawEntry, entry.header());
  }

  private LookupResult recordHit(byte[] rawEntry, Header header) {
    int payloadLength = rawEntry.length - header.length();
    if (payloadLength == 0) {
      return LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE);
    }
    bytesReceived.addAndGet(payloadLength);
    return LookupResult.forHit(
        ByteString.copyFrom(rawEntry, header.length(), payloadLength),
        header.nestedKey() == null ? null : ByteString.copyFrom(header.nestedKey().toBytes()));
  }

  @Override
  public Stats getStats() {
    return new Stats(
        bytesSent.get(),
        bytesReceived.get(),
        requestsSent.get(),
        requestsSent.get(),
        ImmutableList.of(),
        ImmutableList.of(),
        lastMatchStatus.get());
  }

  @Override
  public LookupTopLevelTargetsResult lookupTopLevelTargets(
      long evaluatingVersion,
      String configurationHash,
      boolean useFakeStampData,
      String bazelVersion) {
    LookupTopLevelTargetsResult result =
        LocalSkycacheMetadataStore.verifySelectedBaseline(
            selectedBaseline, evaluatingVersion, configurationHash, useFakeStampData, bazelVersion);
    lastMatchStatus.set(result.status());
    return result;
  }
}
