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
import static com.google.common.util.concurrent.MoreExecutors.directExecutor;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_ANALYSIS_NODE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_EMPTY;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_EXECUTION_NODE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_FILE;
import static com.google.devtools.build.lib.skyframe.serialization.proto.DataType.DATA_TYPE_LISTING;

import com.google.common.collect.ImmutableList;
import com.google.common.util.concurrent.Futures;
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
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;
import javax.annotation.Nullable;

/**
 * Format-v2 Local/shared OSS implementation of {@link RemoteAnalysisCacheClient}.
 *
 * <p>Reads invalidation DAG records exclusively from the snapshot-scoped invalidation store
 * ({@code v2/inv/<snapshotDigest>/}) matching {@code selectedBaseline} (fixing C1), and verifies
 * metadata against the exact selected baseline (fixing M1).
 */
final class LocalSkycacheAnalysisCacheClient implements RemoteAnalysisCacheClient {

  private static final int VALIDITY_HORIZON = 0;

  private final LocalDiskFingerprintValueStore rootStore;
  private final FingerprintValueStore snapshotInvalidationStore;
  private final FileDependencyDeserializer deserializer;
  private final VersionedChangesValidator validator;
  private final LocalSkycacheMetadataStore metadataStore;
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
      LocalSkycacheMetadataStore metadataStore,
      @Nullable BaselineRecord selectedBaseline) {
    this.rootStore = rootStore;
    this.snapshotInvalidationStore = snapshotInvalidationStore;
    this.deserializer = new FileDependencyDeserializer(executor, fingerprinter);
    this.validator = new VersionedChangesValidator(executor, versionedChanges);
    this.metadataStore = metadataStore;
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
    byte[] rawEntry;
    try {
      rawEntry = rootStore.getRawBytesOrNull(key.toByteArray());
    } catch (IOException e) {
      return immediateFuture(LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE));
    }
    if (rawEntry == null || rawEntry.length == 0) {
      return immediateFuture(LookupResult.forMiss(MissReason.MISS_REASON_SKYVALUE_MISS));
    }

    try {
      CodedInputStream codedIn = CodedInputStream.newInstance(rawEntry);
      DataType dataType = DataType.forNumber(codedIn.readEnum());
      if (dataType == null) {
        return immediateFuture(LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE));
      }

      return switch (dataType) {
        case DATA_TYPE_EMPTY -> {
          ByteString payload = remainingBytes(rawEntry, codedIn);
          yield immediateFuture(recordHit(payload, /* invFp= */ null));
        }
        case DATA_TYPE_FILE -> {
          String fileKey = codedIn.readString();
          ByteString payload = remainingBytes(rawEntry, codedIn);
          if (hasNoWorkspaceChanges) {
            yield immediateFuture(recordHit(payload, /* invFp= */ null));
          }
          yield validateFile(fileKey, payload);
        }
        case DATA_TYPE_LISTING -> {
          String listingKey = codedIn.readString();
          ByteString payload = remainingBytes(rawEntry, codedIn);
          if (hasNoWorkspaceChanges) {
            yield immediateFuture(recordHit(payload, /* invFp= */ null));
          }
          yield validateListing(listingKey, payload);
        }
        case DATA_TYPE_ANALYSIS_NODE, DATA_TYPE_EXECUTION_NODE -> {
          PackedFingerprint invKey = PackedFingerprint.readFrom(codedIn);
          ByteString payload = remainingBytes(rawEntry, codedIn);
          ByteString invFp = ByteString.copyFrom(invKey.toBytes());
          if (hasNoWorkspaceChanges) {
            yield immediateFuture(recordHit(payload, invFp));
          }
          yield validateNested(invKey, dataType == DATA_TYPE_ANALYSIS_NODE, payload, invFp);
        }
        default -> immediateFuture(LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE));
      };
    } catch (IOException e) {
      return immediateFuture(LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE));
    }
  }

  private ListenableFuture<LookupResult> validateFile(String fileKey, ByteString payload) {
    FileDependenciesOrFuture depsOrFuture =
        deserializer.getFileDependencies(fileKey, snapshotInvalidationStore);
    return switch (depsOrFuture) {
      case FileDependencies deps ->
          evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), payload);
      case FutureFileDependencies future ->
          Futures.transformAsync(
              future,
              deps -> evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), payload),
              directExecutor());
    };
  }

  private ListenableFuture<LookupResult> validateListing(String listingKey, ByteString payload) {
    ListingDependenciesOrFuture depsOrFuture =
        deserializer.getListingDependencies(listingKey, snapshotInvalidationStore);
    return switch (depsOrFuture) {
      case ListingDependencies deps ->
          evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), payload);
      case FutureListingDependencies future ->
          Futures.transformAsync(
              future,
              deps -> evaluateFileOpMatch(validator.matches(deps, VALIDITY_HORIZON), payload),
              directExecutor());
    };
  }

  private ListenableFuture<LookupResult> evaluateFileOpMatch(
      FileOpMatchResultOrFuture matchOrFuture, ByteString payload) {
    return switch (matchOrFuture) {
      case FileOpMatchResult result -> immediateFuture(toLookupResult(result, payload));
      case FutureFileOpMatchResult future ->
          Futures.transform(future, result -> toLookupResult(result, payload), directExecutor());
    };
  }

  private LookupResult toLookupResult(FileOpMatchResult result, ByteString payload) {
    return result instanceof NoMatch
        ? recordHit(payload, /* invFp= */ null)
        : LookupResult.forMiss(MissReason.MISS_REASON_INVALIDATED);
  }

  private ListenableFuture<LookupResult> validateNested(
      PackedFingerprint invKey, boolean isAnalysisNode, ByteString payload, ByteString invFp) {
    NestedDependenciesOrFuture depsOrFuture =
        deserializer.getNestedDependencies(invKey, snapshotInvalidationStore);
    return switch (depsOrFuture) {
      case NestedDependencies deps ->
          evaluateNestedMatch(
              validator.matches(deps, VALIDITY_HORIZON), isAnalysisNode, payload, invFp);
      case FutureNestedDependencies future ->
          Futures.transformAsync(
              future,
              deps ->
                  evaluateNestedMatch(
                      validator.matches(deps, VALIDITY_HORIZON), isAnalysisNode, payload, invFp),
              directExecutor());
    };
  }

  private ListenableFuture<LookupResult> evaluateNestedMatch(
      NestedMatchResultOrFuture matchOrFuture,
      boolean isAnalysisNode,
      ByteString payload,
      ByteString invFp) {
    return switch (matchOrFuture) {
      case NestedMatchResult result ->
          immediateFuture(toNestedLookupResult(result, isAnalysisNode, payload, invFp));
      case FutureNestedMatchResult future ->
          Futures.transform(
              future,
              result -> toNestedLookupResult(result, isAnalysisNode, payload, invFp),
              directExecutor());
    };
  }

  private LookupResult toNestedLookupResult(
      NestedMatchResult result, boolean isAnalysisNode, ByteString payload, ByteString invFp) {
    return switch (result) {
      case NoMatch _ -> recordHit(payload, invFp);
      case SourceMatch _ ->
          isAnalysisNode
              ? recordHit(payload, invFp)
              : LookupResult.forMiss(MissReason.MISS_REASON_INVALIDATED);
      case AnalysisMatch _, AnalysisAndSourceMatch _, AlwaysMatch _ ->
          LookupResult.forMiss(MissReason.MISS_REASON_INVALIDATED);
    };
  }

  private LookupResult recordHit(ByteString payload, @Nullable ByteString invFp) {
    if (payload.isEmpty()) {
      return LookupResult.forMiss(MissReason.MISS_REASON_INFRA_FAILURE);
    }
    bytesReceived.addAndGet(payload.size());
    return LookupResult.forHit(payload, invFp);
  }

  private static ByteString remainingBytes(byte[] rawEntry, CodedInputStream codedIn) {
    int offset = codedIn.getTotalBytesRead();
    return ByteString.copyFrom(rawEntry, offset, rawEntry.length - offset);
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
        metadataStore.verifySelectedBaseline(
            selectedBaseline, evaluatingVersion, configurationHash, useFakeStampData, bazelVersion);
    lastMatchStatus.set(result.status());
    return result;
  }
}
