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
import static java.util.concurrent.ForkJoinPool.commonPool;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.google.common.hash.HashCode;
import com.google.common.util.concurrent.ListenableFuture;
import com.google.devtools.build.lib.analysis.BlazeVersionInfo;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeExecutor;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeExecutorOwner;
import com.google.devtools.build.lib.events.Event;
import com.google.devtools.build.lib.events.EventHandler;
import com.google.devtools.build.lib.runtime.CommandEnvironment;
import com.google.devtools.build.lib.server.FailureDetails.FailureDetail;
import com.google.devtools.build.lib.server.FailureDetails.RemoteAnalysisCaching;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.Fingerprinter;
import com.google.devtools.build.lib.skyframe.serialization.FrontierNodeVersion;
import com.google.devtools.build.lib.skyframe.serialization.InMemoryFingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.SkycacheMetadataParams;
import com.google.devtools.build.lib.skyframe.serialization.analysis.ClientId.SnapshotClientId;
import com.google.devtools.build.lib.skyframe.serialization.analysis.ExternalEnvHasher.ExternalEnv;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalDiskFingerprintValueStore.DirIdentity;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalDiskFingerprintValueStore.StoreLock;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.BaselineRecord;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.UploadContext;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheWorkspaceState.GitContext;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheWorkspaceState.WorkspaceDiff;
import com.google.devtools.build.lib.util.AbruptExitException;
import com.google.devtools.build.lib.util.DetailedExitCode;
import com.google.devtools.build.lib.util.StringEncoding;
import com.google.devtools.build.lib.versioning.LongVersionGetter;
import com.google.devtools.build.lib.vfs.Path;
import com.google.devtools.build.lib.vfs.Root;
import com.google.devtools.build.skyframe.IntVersion;
import java.io.IOException;
import java.nio.file.InvalidPathException;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Optional;
import javax.annotation.Nullable;

/**
 * Format-v4 {@link RemoteAnalysisCachingServicesSupplier} powering OSS Local/Shared Skycache when
 * {@code --experimental_local_skycache_dir} and/or {@code --experimental_local_skycache_base_dir}
 * are set, and falling back to the stock in-memory store when neither is set.
 */
public final class LocalSkycacheServicesSupplier implements RemoteAnalysisCachingServicesSupplier {

  /**
   * Session result prepared before {@link FrontierNodeVersion} construction. If {@code disabled} is
   * true (e.g. unsupported checkout state or requested baseline absent), {@link
   * RemoteAnalysisCacheFactory} falls back immediately to pure local evaluation (fixing M1).
   */
  record PreparedSession(
      boolean disabled, IntVersion evaluatingVersion, Optional<ClientId> clientId) {
    static PreparedSession disabledSession() {
      return new PreparedSession(true, IntVersion.of(Long.MIN_VALUE), Optional.empty());
    }
  }

  private static final SafeExecutorOwner COMMAND_EXECUTOR = new SafeExecutorOwner(commonPool());
  private static final ListenableFuture<FingerprintValueStore> FALLBACK_IN_MEMORY_STORE =
      immediateFuture(new InMemoryFingerprintValueStore());

  @Nullable private DirIdentity activeBaseIdentity;
  @Nullable private DirIdentity activeLocalIdentity;
  @Nullable private LocalDiskFingerprintValueStore diskStore;
  @Nullable private LocalSkycacheMetadataStore baseMetadataStore;
  @Nullable private LocalSkycacheMetadataStore localMetadataStore;
  @Nullable private FingerprintValueStore activeInvalidationStore;
  @Nullable private LocalSkycacheAnalysisCacheClient analysisCacheClient;
  @Nullable private LocalSkycacheMetadataParams metadataParams;

  @Nullable
  PreparedSession prepareSession(
      CommandEnvironment env,
      RemoteAnalysisCachingOptions options,
      String trimmedConfigChecksum,
      byte[] starlarkSemanticsFingerprint,
      HashCode blazeInstallMD5,
      boolean useFakeStampData,
      Fingerprinter fingerprinter)
      throws AbruptExitException {
    String baseDirStr = options.getLocalSkycacheBaseDir();
    String localDirStr = options.getLocalSkycacheDir();
    boolean hasBase = baseDirStr != null && !baseDirStr.isEmpty();
    boolean hasLocal = localDirStr != null && !localDirStr.isEmpty();
    if (!hasBase && !hasLocal) {
      clearLocalState();
      return null;
    }

    RemoteAnalysisCacheMode mode = options.getMode();
    if (mode.isUploadEnabled() && !hasLocal) {
      clearLocalState();
      throw fail(
          "Local Skycache upload requires --experimental_local_skycache_dir;"
              + " --experimental_local_skycache_base_dir is strictly read-only.");
    }

    try {
      java.nio.file.Path rawBase = hasBase ? java.nio.file.Path.of(baseDirStr) : null;
      java.nio.file.Path rawLocal = hasLocal ? java.nio.file.Path.of(localDirStr) : null;
      DirIdentity baseIdentity =
          rawBase != null ? LocalDiskFingerprintValueStore.inspectDirIdentity(rawBase) : null;
      DirIdentity localIdentity =
          rawLocal != null ? LocalDiskFingerprintValueStore.inspectDirIdentity(rawLocal) : null;
      java.nio.file.Path baseDir = baseIdentity != null ? baseIdentity.canonicalPath() : null;
      java.nio.file.Path localDir = localIdentity != null ? localIdentity.canonicalPath() : null;
      java.nio.file.Path workspaceRoot = java.nio.file.Path.of(env.getWorkspace().getPathString());
      java.nio.file.Path outputBase =
          env.getDirectories().getOutputBase() != null
              ? java.nio.file.Path.of(env.getDirectories().getOutputBase().getPathString())
              : null;
      java.nio.file.Path execRoot =
          env.getDirectories().getExecRootBase() != null
              ? java.nio.file.Path.of(env.getDirectories().getExecRoot().getPathString())
              : null;

      String describeDirs = describeDirs(baseDir, localDir);

      ensureStoreInitialized(baseIdentity, localIdentity);
      diskStore.abortAllStaging();
      diskStore.clearUploadKeyTracking();
      diskStore.resetStats();

      GitContext gitCtx = LocalSkycacheWorkspaceState.inspectGitContext(workspaceRoot);
      String headCommit = gitCtx.headCommit();
      String workspacePrefix = gitCtx.workspacePrefix();
      ExternalEnv externalEnv = LocalSkycacheWorkspaceState.computeExternalEnv(workspaceRoot, env);
      String externalEnvHash = externalEnv.hash();

      FrontierNodeVersion probeVersion =
          new FrontierNodeVersion(
              trimmedConfigChecksum,
              blazeInstallMD5,
              starlarkSemanticsFingerprint,
              IntVersion.of(1),
              options.getAnalysisCacheKeyDistinguisherForTesting() == null
                  ? ""
                  : options.getAnalysisCacheKeyDistinguisherForTesting(),
              useFakeStampData,
              Optional.empty());
      String configAndStarlarkHash = probeVersion.getConfigAndStarlarkSemanticsHash();
      String bazelVersion =
          probeVersion.getReleaseVersionAndInstallationHash(BlazeVersionInfo.instance());

      metadataParams = new LocalSkycacheMetadataParams();

      if (mode.isUploadEnabled()) {
        WorkspaceDiff headDiff =
            LocalSkycacheWorkspaceState.computeDiffFromBaseline(
                workspaceRoot, headCommit, outputBase, execRoot);
        boolean clean = headDiff.isEmpty();
        String dirtyStateHash = null;
        if (!clean) {
          if (!options.getSkycacheAllowDirtyUpload()) {
            throw fail(
                String.format(
                    "Local Skycache upload requires a clean Git working tree (%d changed/untracked"
                        + " files). Commit/stash changes or pass"
                        + " --experimental_skycache_allow_dirty_upload.",
                    headDiff.totalChangedFiles()));
          }
          dirtyStateHash = headDiff.diffFingerprint();
        }

        String snapshotDigest =
            LocalSkycacheWorkspaceState.computeSnapshotDigest(
                headCommit, workspacePrefix, externalEnvHash, dirtyStateHash);
        long evalVersion =
            LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snapshotDigest);

        String rdepsOut = options.getLocalSkycacheRdepsOut();
        boolean rdepsOnly = rdepsOut != null && !rdepsOut.isEmpty();

        // Refresh chunks before upload deduplication check (skipped in rdeps-only staging mode).
        if (!rdepsOnly) {
          diskStore.refreshChunks();
        }

        int maxChunksMb = options.getLocalSkycacheMaxChunksMb();
        boolean gcEnabled =
            !rdepsOnly && maxChunksMb > 0 && !mode.isRetrievalEnabled() && !diskStore.hasBaseStore();
        if (gcEnabled) {
          diskStore.beginUploadKeyTracking();
        }

        // C1: Namespace all invalidation records strictly by full 256-bit snapshotDigest!
        activeInvalidationStore =
            diskStore.scopedInvalidationStore(snapshotDigest, /* returnNullOnMissing= */ false);

        final String expectedDirtyHash = dirtyStateHash;
        // C3: Post-build consistency check before publishing manifest.
        String requiredBaseStoreId =
            diskStore.deduplicatesAgainstBase() ? diskStore.getBaseStoreId() : "";
        LocalDiskFingerprintValueStore activeStoreForUpload = diskStore;
        UploadContext uploadCtx =
            new UploadContext(
                snapshotDigest,
                headCommit,
                workspacePrefix,
                externalEnvHash,
                clean,
                dirtyStateHash == null ? "" : dirtyStateHash,
                requiredBaseStoreId,
                activeStoreForUpload::getBaseLoadedChunkSegmentNames,
                () -> {
                  GitContext postGit =
                      LocalSkycacheWorkspaceState.inspectGitContext(workspaceRoot);
                  if (!postGit.headCommit().equals(headCommit)
                      || !postGit.workspacePrefix().equals(workspacePrefix)) {
                    env.getReporter()
                        .handle(
                            Event.warn(
                                "Local Skycache: HEAD changed during priming; aborting manifest"
                                    + " publication."));
                    return false;
                  }
                  String postExt =
                      LocalSkycacheWorkspaceState.computeExternalEnv(workspaceRoot, env).hash();
                  if (!postExt.equals(externalEnvHash)) {
                    env.getReporter()
                        .handle(
                            Event.warn(
                                "Local Skycache: external env changed during priming; aborting"
                                    + " manifest publication."));
                    return false;
                  }
                  WorkspaceDiff postDiff =
                      LocalSkycacheWorkspaceState.computeDiffFromBaseline(
                          workspaceRoot, headCommit, outputBase, execRoot);
                  String postDirty = postDiff.isEmpty() ? null : postDiff.diffFingerprint();
                  boolean consistent =
                      (expectedDirtyHash == null && postDirty == null)
                          || (expectedDirtyHash != null && expectedDirtyHash.equals(postDirty));
                  if (!consistent) {
                    env.getReporter()
                        .handle(
                            Event.warn(
                                "Local Skycache: working tree mutated during priming; aborting"
                                    + " manifest publication."));
                    return false;
                  }
                  // Atomically seal & publish all v6 segment packfiles BEFORE the manifest becomes
                  // visible to any reader process.
                  diskStore.flushAllSegments();
                  return true;
                },
                activeStoreForUpload::acquireExclusiveStoreLock,
                manifestFileId -> {
                  if (gcEnabled) {
                    activeStoreForUpload.writeLiveKeysFile(manifestFileId);
                  }
                  byte[] skr1Bytes = localMetadataStore.consumeStagedReverseIndex();
                  if (skr1Bytes != null && localDir != null) {
                    LocalSkycacheRdepsWriter.publishBaselineDir(
                        localDir, manifestFileId, headCommit, configAndStarlarkHash, skr1Bytes);
                  }
                },
                manifestFileId -> {
                  runPostPublishMaintenance(
                      activeStoreForUpload,
                      localMetadataStore,
                      localDir,
                      manifestFileId,
                      gcEnabled,
                      maxChunksMb,
                      options.getLocalSkycacheCompactThreshold(),
                      options.getLocalSkycacheRetainBaselines(),
                      env.getReporter());
                },
                externalEnv.parts());
        localMetadataStore.setReverseIndexFlagsHash(configAndStarlarkHash);
        localMetadataStore.setReverseIndexOutputPath(rdepsOut);
        localMetadataStore.setReverseIndexWorkspaceComplete(
            LocalSkycacheRdepsWriter.isWorkspaceCompleteTargetPatterns(
                env.getOptions().getResidue()));
        localMetadataStore.setCurrentUploadContext(uploadCtx);

        Root wsRoot = Root.fromPath(env.getDirectories().getWorkspace());
        env.setVersionGetter(new LocalSkycacheVersionGetter(wsRoot));

        env.getReporter()
            .handle(
                Event.info(
                    String.format(
                        "Local Skycache v2 upload: %s baseline=%s%s snapshot=%s evalVersion=%d",
                        describeDirs,
                        headCommit.substring(0, Math.min(12, headCommit.length())),
                        clean ? " (clean)" : " (dirty-snapshot)",
                        snapshotDigest.substring(0, 12),
                        evalVersion)));

        Optional<ClientId> clientId =
            Optional.of(new SnapshotClientId("local-v2-upload:" + snapshotDigest, 0));
        analysisCacheClient =
            new LocalSkycacheAnalysisCacheClient(
                diskStore,
                diskStore.scopedInvalidationStore(snapshotDigest, /* returnNullOnMissing= */ true),
                COMMAND_EXECUTOR,
                fingerprinter,
                new VersionedChanges(ImmutableList.of()),
                /* selectedBaseline= */ null);
        return new PreparedSession(false, IntVersion.of(evalVersion), clientId);
      }

      // Download mode: pin baseline manifest + chunk mappings + invalidation mappings atomically
      // under shared v6/gc.lock so concurrent destructive GC cannot unlink a selected generation
      // mid-selection. Retries up to 3 times if a selected manifest disappears between ranking and
      // pinning.
      BaselineRecord baseline = null;
      WorkspaceDiff diffFromBaseline = null;
      FingerprintValueStore invStore = null;
      BaselineMissReport.State missState = BaselineMissReport.State.STORE_CHANGED;
      BaselineQuery query = null;
      List<BaselineRecord> allBaselines = null;
      for (int attempt = 0; attempt < 3; attempt++) {
        allBaselines = new ArrayList<>();
        String activeBaseStoreId;
        ImmutableList<String> activeBaseChunkSegments;
        try (StoreLock ignoredSharedLock = diskStore.acquireSharedStoreLock()) {
          if (localMetadataStore != null) {
            allBaselines.addAll(localMetadataStore.listBaselines());
          }
          if (baseMetadataStore != null) {
            // Base layer baselines must be standalone (never require a third lower layer).
            for (BaselineRecord baseRec : baseMetadataStore.listBaselines()) {
              if (baseRec.requiredBaseStoreId().isEmpty()) {
                allBaselines.add(baseRec);
              }
            }
          }
          // Refresh chunks AFTER listing baseline manifests under shared lock so any segment
          // published immediately before a listed manifest is visible.
          diskStore.refreshChunks();
          activeBaseStoreId =
              diskStore.isReadOnly() ? diskStore.getStoreId() : diskStore.getBaseStoreId();
          activeBaseChunkSegments =
              diskStore.isReadOnly()
                  ? diskStore.getLoadedChunkSegmentNames()
                  : diskStore.getBaseLoadedChunkSegmentNames();
        }

        boolean hasDirtyBaseline = false;
        for (BaselineRecord rec : allBaselines) {
          if (!rec.clean()) {
            hasDirtyBaseline = true;
            break;
          }
        }
        String currentDirtyHash = null;
        if (hasDirtyBaseline) {
          WorkspaceDiff headDiff =
              LocalSkycacheWorkspaceState.computeDiffFromBaseline(
                  workspaceRoot, headCommit, outputBase, execRoot);
          currentDirtyHash = headDiff.isEmpty() ? null : headDiff.diffFingerprint();
        }

        query =
            new BaselineQuery(
                bazelVersion,
                configAndStarlarkHash,
                externalEnvHash,
                workspacePrefix,
                useFakeStampData,
                headCommit,
                options.getSkycacheBaselineCommit(),
                currentDirtyHash,
                activeBaseStoreId,
                ImmutableSet.copyOf(activeBaseChunkSegments));
        List<BaselineRecord> rankedBaselines =
            LocalSkycacheMetadataStore.rankCompatibleBaselines(allBaselines, query);

        BaselineRecord candidateSelected = null;
        WorkspaceDiff candidateDiff = null;
        for (BaselineRecord candidate : rankedBaselines) {
          if (!candidate.clean()) {
            candidateSelected = candidate;
            candidateDiff =
                new WorkspaceDiff(
                    ImmutableSet.of(),
                    ImmutableSet.of(),
                    ImmutableSet.of(),
                    candidate.dirtyStateHash());
            break;
          }
          try {
            candidateDiff =
                LocalSkycacheWorkspaceState.computeDiffFromBaseline(
                    workspaceRoot, candidate.baseCommitSha(), outputBase, execRoot);
            candidateSelected = candidate;
            break;
          } catch (IOException candidateErr) {
            env.getReporter()
                .handle(
                    Event.warn(
                        String.format(
                            "Local Skycache v2 download: skipping unusable baseline %s (%s)",
                            candidate
                                .baseCommitSha()
                                .substring(0, Math.min(12, candidate.baseCommitSha().length())),
                            candidateErr.getMessage())));
          }
        }

        if (candidateSelected == null || candidateDiff == null) {
          baseline = null;
          diffFromBaseline = null;
          missState =
              allBaselines.isEmpty()
                  ? BaselineMissReport.State.NO_MANIFESTS
                  : rankedBaselines.isEmpty()
                      ? BaselineMissReport.State.ALL_REJECTED
                      : BaselineMissReport.State.DIFF_FAILED;
          break;
        }

        // Re-verify manifest presence under shared lock and pin chunk + invalidation mappings
        // together before releasing shared protection.
        try (StoreLock ignoredSharedLock = diskStore.acquireSharedStoreLock()) {
          boolean stillExists =
              (localMetadataStore != null
                      && localMetadataStore.manifestExists(candidateSelected.manifestFileId()))
                  || (baseMetadataStore != null
                      && baseMetadataStore.manifestExists(candidateSelected.manifestFileId()));
          if (!stillExists) {
            continue;
          }
          diskStore.refreshChunks();
          if (!candidateSelected.requiredBaseStoreId().isEmpty()) {
            ImmutableList<String> curBaseSegs =
                diskStore.isReadOnly()
                    ? diskStore.getLoadedChunkSegmentNames()
                    : diskStore.getBaseLoadedChunkSegmentNames();
            if (!curBaseSegs.containsAll(candidateSelected.requiredBaseChunkSegments())) {
              continue;
            }
          }
          invStore =
              diskStore.scopedInvalidationStore(
                  candidateSelected.snapshotDigest(), /* returnNullOnMissing= */ true);
          baseline = candidateSelected;
          diffFromBaseline = candidateDiff;
          missState = BaselineMissReport.State.INVALIDATION_DATA_MISSING;
          break;
        }
      }

      if (baseline == null || diffFromBaseline == null || invStore == null) {
        // M1: Explicitly disable Skycache reuse (never fall back to hitting another baseline!).
        // This command cannot read the store, so do not keep the packs mapped.
        closeStores();
        env.getReporter()
            .handle(
                Event.info(
                    String.format(
                        "Local Skycache v2 download: no compatible primed baseline found in %s"
                            + "; falling back to local evaluation. %s",
                        describeDirs,
                        BaselineMissReport.describe(
                            missState, query, externalEnv.parts(), allBaselines))));
        return PreparedSession.disabledSession();
      }

      VersionedChanges versionedChanges = diffFromBaseline.toVersionedChanges();
      activeInvalidationStore = invStore;
      analysisCacheClient =
          new LocalSkycacheAnalysisCacheClient(
              diskStore,
              invStore,
              COMMAND_EXECUTOR,
              fingerprinter,
              versionedChanges,
              baseline);

      String buildDefSummary = summarizeBuildDefChanges(diffFromBaseline);
      env.getReporter()
          .handle(
              Event.info(
                  String.format(
                      "Local Skycache v2 download: %s baseline=%s snapshot=%s head=%s"
                          + " diffFiles=%d (inPlace=%d, structural=%d)%s",
                      describeDirs,
                      baseline
                          .baseCommitSha()
                          .substring(0, Math.min(12, baseline.baseCommitSha().length())),
                      baseline.snapshotDigest().substring(0, 12),
                      headCommit.substring(0, Math.min(12, headCommit.length())),
                      diffFromBaseline.totalChangedFiles(),
                      diffFromBaseline.modifiedInPlaceInternalPaths().size(),
                      diffFromBaseline.structuralOrUntrackedInternalPaths().size(),
                      buildDefSummary)));

      Optional<ClientId> clientId =
          Optional.of(
              new SnapshotClientId(
                  "local-v2:" + baseline.snapshotDigest() + ":" + diffFromBaseline.diffFingerprint(),
                  0));
      return new PreparedSession(false, IntVersion.of(baseline.evaluatingVersion()), clientId);
    } catch (IOException | InvalidPathException e) {
      closeStores();
      if (mode.isUploadEnabled()) {
        throw fail("Local Skycache v2 upload refused (fail-closed): " + e.getMessage());
      }
      // Download mode fails closed to pure local evaluation whenever workspace/options cannot be
      // soundly verified (H2, H6, H7, H8, C2.3).
      env.getReporter()
          .handle(
              Event.warn(
                  "Local Skycache v2 download disabled (fail-closed): "
                      + e.getMessage()
                      + ". Falling back to local evaluation."));
      return PreparedSession.disabledSession();
    }
  }

  private synchronized void ensureStoreInitialized(
      @Nullable DirIdentity baseIdentity, @Nullable DirIdentity localIdentity) throws IOException {
    if (diskStore == null
        || !Objects.equals(baseIdentity, activeBaseIdentity)
        || !Objects.equals(localIdentity, activeLocalIdentity)) {
      closeStores();

      java.nio.file.Path baseDir = baseIdentity != null ? baseIdentity.canonicalPath() : null;
      java.nio.file.Path localDir = localIdentity != null ? localIdentity.canonicalPath() : null;
      LocalDiskFingerprintValueStore newStore =
          LocalDiskFingerprintValueStore.openLayered(baseDir, localDir);
      try {
        LocalSkycacheMetadataStore newBaseMeta =
            baseDir != null
                ? LocalSkycacheMetadataStore.openReadOnly(
                    baseDir.resolve(LocalDiskFingerprintValueStore.FORMAT_VERSION_DIR))
                : null;
        LocalSkycacheMetadataStore newLocalMeta =
            localDir != null
                ? new LocalSkycacheMetadataStore(
                    newStore.getV2Root(), newStore.getCanonicalCacheDir(), baseDir)
                : null;
        diskStore = newStore;
        baseMetadataStore = newBaseMeta;
        localMetadataStore = newLocalMeta;
        // Re-inspect localIdentity after creation so its newly persisted v4 inode & store.id match
        // subsequent commands without reopening unnecessarily.
        activeBaseIdentity = baseIdentity;
        activeLocalIdentity =
            localDir != null ? LocalDiskFingerprintValueStore.inspectDirIdentity(localDir) : null;
      } catch (IOException | RuntimeException e) {
        newStore.close();
        throw e;
      }
    } else if (localIdentity != null) {
      // Revalidate writable directories on persistent store reuse so post-open symlink
      // substitutions under localDir cannot redirect writes into baseDir.
      diskStore.validateWritableDirectories();
      if (localMetadataStore != null) {
        localMetadataStore.validateWritableDirectories();
      }
    }
  }

  /**
   * Unmaps the packs and drops the block cache. {@link #ensureStoreInitialized} opens the store
   * again for the next command that needs it. The Skyframe graph does not refer to the store.
   */
  @Override
  public void trimIdleResources() {
    closeStores();
  }

  synchronized int openSegmentHandleCountForTesting() {
    return diskStore == null ? 0 : diskStore.openSegmentHandleCountForTesting();
  }

  @Nullable
  synchronized LocalDiskFingerprintValueStore getDiskStoreForTesting() {
    return diskStore;
  }

  private synchronized void closeStores() {
    clearLocalState();
    if (diskStore != null) {
      diskStore.close();
      diskStore = null;
    }
    baseMetadataStore = null;
    localMetadataStore = null;
    activeBaseIdentity = null;
    activeLocalIdentity = null;
  }

  private static String describeDirs(
      @Nullable java.nio.file.Path baseDir, @Nullable java.nio.file.Path localDir) {
    if (baseDir != null && localDir != null) {
      return "baseDir=" + baseDir + " (ro) localDir=" + localDir;
    }
    if (baseDir != null) {
      return "baseDir=" + baseDir + " (ro)";
    }
    return "dir=" + localDir;
  }

  private void clearLocalState() {
    if (diskStore != null) {
      diskStore.abortAllStaging();
    }
    activeInvalidationStore = null;
    analysisCacheClient = null;
    metadataParams = null;
    if (localMetadataStore != null) {
      localMetadataStore.setCurrentUploadContext(null);
    }
  }

  static void runPostPublishMaintenance(
      LocalDiskFingerprintValueStore store,
      LocalSkycacheMetadataStore metaStore,
      String manifestFileId,
      boolean gcEnabled,
      int maxChunksMb,
      int compactThreshold,
      int retainBaselines,
      @Nullable EventHandler reporter) {
    runPostPublishMaintenance(
        store,
        metaStore,
        null,
        manifestFileId,
        gcEnabled,
        maxChunksMb,
        compactThreshold,
        retainBaselines,
        reporter);
  }

  static void runPostPublishMaintenance(
      LocalDiskFingerprintValueStore store,
      LocalSkycacheMetadataStore metaStore,
      @Nullable java.nio.file.Path cacheRoot,
      String manifestFileId,
      boolean gcEnabled,
      int maxChunksMb,
      int compactThreshold,
      int retainBaselines,
      @Nullable EventHandler reporter) {
    if (store.hasBaseStore()) {
      return;
    }
    try {
      int effectiveRetain = gcEnabled ? Math.max(2, retainBaselines) : retainBaselines;
      long maxChunksBytes = gcEnabled ? (long) maxChunksMb * 1024L * 1024L : 0L;
      long chunkBytesBefore = store.getLoadedChunkTotalBytes();
      if (gcEnabled && chunkBytesBefore > maxChunksBytes) {
        LocalDiskFingerprintValueStore.CompactionStats stats =
            store.compactWithLiveChunkGc(
                metaStore, manifestFileId, /* retainManifests= */ 2, maxChunksBytes);
        long chunkBytesAfter = store.getLoadedChunkTotalBytes();
        if (stats.chunksRewritten()) {
          if (reporter != null) {
            reporter.handle(
                Event.info(
                    String.format(
                        "Local Skycache v5 GC compacted: chunks %d -> %d"
                            + " (%.1f MB -> %.1f MB, kept=%d, dropped=%d, wrote=%.1f MB,"
                            + " manifestsPruned=%d, invPruned=%d, %d ms)",
                        stats.chunkSegmentsBefore(),
                        stats.chunkSegmentsAfter(),
                        chunkBytesBefore / (1024.0 * 1024.0),
                        chunkBytesAfter / (1024.0 * 1024.0),
                        stats.chunkSegmentsKept(),
                        stats.chunkSegmentsDroppedZeroCopy(),
                        stats.bytesWritten() / (1024.0 * 1024.0),
                        stats.manifestsPruned(),
                        stats.invDirsPruned(),
                        stats.elapsedMs())));
          }
          pruneBaselineRdepsDirs(cacheRoot, metaStore);
          return;
        }
      }

      if (compactThreshold > 0 && store.getLoadedChunkSegmentNames().size() >= compactThreshold) {
        LocalDiskFingerprintValueStore.CompactionStats stats =
            store.compact(metaStore, effectiveRetain);
        if (reporter != null) {
          reporter.handle(
              Event.info(
                  String.format(
                      "Local Skycache v5 compacted: chunks %d -> %d, wrote=%.1f MB,"
                          + " invCompacted=%d, manifestsPruned=%d, invPruned=%d, %d ms",
                      stats.chunkSegmentsBefore(),
                      stats.chunkSegmentsAfter(),
                      stats.bytesWritten() / (1024.0 * 1024.0),
                      stats.invNamespacesCompacted(),
                      stats.manifestsPruned(),
                      stats.invDirsPruned(),
                      stats.elapsedMs())));
        }
        pruneBaselineRdepsDirs(cacheRoot, metaStore);
        return;
      }
      if (gcEnabled) {
        // Bound retained manifests + v6/live/*.keys sidecars even on fully deduplicated uploads
        // that stay below chunk-GC and segment-count thresholds.
        store.pruneExcessManifestsAndLiveKeys(metaStore, effectiveRetain);
        pruneBaselineRdepsDirs(cacheRoot, metaStore);
      }
    } catch (IOException compactErr) {
      if (reporter != null) {
        reporter.handle(
            Event.warn(
                "Local Skycache v5 post-upload compaction skipped: " + compactErr.getMessage()));
      }
    } finally {
      store.clearUploadKeyTracking();
    }
  }

  private static void pruneBaselineRdepsDirs(
      @Nullable java.nio.file.Path cacheRoot, LocalSkycacheMetadataStore metaStore)
      throws IOException {
    if (cacheRoot == null) {
      return;
    }
    java.util.Set<String> keepIds = new java.util.HashSet<>();
    for (BaselineRecord rec : metaStore.listBaselinesStrict()) {
      keepIds.add(rec.manifestFileId());
    }
    LocalSkycacheRdepsWriter.pruneBaselinesExcept(cacheRoot, keepIds);
  }

  static final int MAX_BUILD_DEF_SUMMARY_CHARS = 256;

  static String summarizeBuildDefChanges(WorkspaceDiff diff) {
    List<String> defs = new ArrayList<>();
    for (String p : diff.modifiedInPlaceInternalPaths()) {
      if (isBuildDefinitionPath(p)) {
        defs.add(p);
      }
    }
    for (String p : diff.structuralOrUntrackedInternalPaths()) {
      if (isBuildDefinitionPath(p)) {
        defs.add(p);
      }
    }
    if (defs.isEmpty()) {
      return "";
    }
    defs.sort(String::compareTo);
    int limit = Math.min(5, defs.size());
    StringBuilder sb = new StringBuilder(" buildDefs=[");
    int rendered = 0;
    for (int i = 0; i < limit; i++) {
      String unicode = StringEncoding.internalToUnicode(defs.get(i));
      String sep = rendered > 0 ? ", " : "";
      int suffixReserve =
          defs.size() > (rendered + 1)
              ? (", +" + (defs.size() - rendered - 1) + " more]").length()
              : 1;
      int maxEntryChars = MAX_BUILD_DEF_SUMMARY_CHARS - sb.length() - sep.length() - suffixReserve;
      if (rendered > 0 && maxEntryChars < 12) {
        break;
      }
      sb.append(sep);
      boolean truncated = appendEscapedPathBounded(sb, unicode, Math.max(8, maxEntryChars));
      rendered++;
      if (truncated) {
        break;
      }
    }
    if (defs.size() > rendered) {
      sb.append(", +").append(defs.size() - rendered).append(" more");
    }
    sb.append(']');
    return sb.toString();
  }

  /**
   * Appends {@code path} with ASCII/Unicode control, format, bidi, line/paragraph separator, and
   * delimiter code points escaped, truncating atomically at complete code-point/escape-token
   * boundaries without ever splitting a surrogate pair or escape sequence.
   *
   * @return {@code true} if the path was truncated with {@code "..."}.
   */
  private static boolean appendEscapedPathBounded(StringBuilder dst, String path, int maxChars) {
    int startLen = dst.length();
    int safeTruncateLen = startLen;
    int i = 0;
    while (i < path.length()) {
      int cp = path.codePointAt(i);
      int cpChars = Character.charCount(cp);
      String token = escapeCodePoint(cp);
      if ((dst.length() - startLen) + token.length() > maxChars) {
        dst.setLength(safeTruncateLen);
        dst.append("...");
        return true;
      }
      dst.append(token);
      if ((dst.length() - startLen) + 3 <= maxChars) {
        safeTruncateLen = dst.length();
      }
      i += cpChars;
    }
    return false;
  }

  private static String escapeCodePoint(int cp) {
    if (cp == '\\') {
      return "\\\\";
    } else if (cp == '\n') {
      return "\\n";
    } else if (cp == '\r') {
      return "\\r";
    } else if (cp == '\t') {
      return "\\t";
    } else if (cp == ',' || cp == '[' || cp == ']') {
      return "\\" + (char) cp;
    }
    int type = Character.getType(cp);
    if (Character.isISOControl(cp)
        || type == Character.CONTROL
        || type == Character.FORMAT
        || type == Character.LINE_SEPARATOR
        || type == Character.PARAGRAPH_SEPARATOR
        || type == Character.SURROGATE
        || type == Character.UNASSIGNED) {
      return cp <= 0xFFFF
          ? String.format("\\u%04x", cp)
          : String.format("\\U%08x", cp);
    }
    return new String(Character.toChars(cp));
  }

  private static boolean isBuildDefinitionPath(String path) {
    int slash = path.lastIndexOf('/');
    String base = slash >= 0 ? path.substring(slash + 1) : path;
    return base.equals("BUILD")
        || base.equals("BUILD.bazel")
        || base.endsWith(".bzl")
        || base.equals("MODULE.bazel")
        || base.equals(".bazelrc");
  }

  private static AbruptExitException fail(String message) {
    return new AbruptExitException(
        DetailedExitCode.of(
            FailureDetail.newBuilder()
                .setMessage(message)
                .setRemoteAnalysisCaching(
                    RemoteAnalysisCaching.newBuilder()
                        .setCode(RemoteAnalysisCaching.Code.INCOMPATIBLE_OPTIONS))
                .build()));
  }

  @Override
  public ListenableFuture<? extends FingerprintValueStore> getFingerprintValueStore() {
    if (diskStore != null && metadataParams != null) {
      return immediateFuture(diskStore);
    }
    return FALLBACK_IN_MEMORY_STORE;
  }

  @Override
  @Nullable
  public ListenableFuture<? extends FingerprintValueStore> getInvalidationStore() {
    if (activeInvalidationStore != null) {
      return immediateFuture(activeInvalidationStore);
    }
    return null;
  }

  @Override
  @Nullable
  public ListenableFuture<? extends RemoteAnalysisCacheClient> getAnalysisCacheClient() {
    if (analysisCacheClient != null) {
      return immediateFuture(analysisCacheClient);
    }
    return null;
  }

  @Override
  @Nullable
  public ListenableFuture<? extends RemoteAnalysisMetadataWriter> getMetadataWriter() {
    if (localMetadataStore != null && metadataParams != null) {
      return immediateFuture(localMetadataStore);
    }
    return null;
  }

  @Override
  @Nullable
  public SkycacheMetadataParams getSkycacheMetadataParams() {
    return metadataParams;
  }

  @Override
  public SafeExecutor getCommandExecutor() {
    return COMMAND_EXECUTOR;
  }

  @Override
  public void resetCommandState() {
    clearLocalState();
  }

  @Override
  public synchronized void blazeShutdown() {
    closeStores();
  }

  /**
   * {@link LongVersionGetter} for snapshot-namespaced Local Skycache v2 baselines: only the main
   * workspace root is tracked per-file (external/install roots are pinned by {@code
   * externalEnvHash} and {@code blazeInstallMD5}), and workspace-reentry symlinks are forbidden for
   * cross-worktree portability (H9).
   */
  static final class LocalSkycacheVersionGetter implements LongVersionGetter {
    private final Root workspaceRoot;

    LocalSkycacheVersionGetter(Root workspaceRoot) {
      this.workspaceRoot = workspaceRoot;
    }

    @Override
    public long getFilePathOrSymlinkVersion(Path path) {
      return MINIMAL;
    }

    @Override
    public long getDirectoryListingVersion(Path path) {
      return MINIMAL;
    }

    @Override
    public long getNonexistentPathVersion(Path path) {
      return MINIMAL;
    }

    @Override
    public boolean isUntrackedConstantRoot(Root root) {
      return !workspaceRoot.equals(root);
    }

    @Override
    public boolean forbidWorkspaceReentrySymlinks() {
      return true;
    }
  }
}
