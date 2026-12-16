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
import com.google.devtools.build.lib.runtime.CommandEnvironment;
import com.google.devtools.build.lib.server.FailureDetails.FailureDetail;
import com.google.devtools.build.lib.server.FailureDetails.RemoteAnalysisCaching;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.Fingerprinter;
import com.google.devtools.build.lib.skyframe.serialization.FrontierNodeVersion;
import com.google.devtools.build.lib.skyframe.serialization.InMemoryFingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.SkycacheMetadataParams;
import com.google.devtools.build.lib.skyframe.serialization.analysis.ClientId.SnapshotClientId;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.BaselineRecord;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.UploadContext;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheWorkspaceState.GitContext;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheWorkspaceState.WorkspaceDiff;
import com.google.devtools.build.lib.util.AbruptExitException;
import com.google.devtools.build.lib.util.DetailedExitCode;
import com.google.devtools.build.lib.versioning.LongVersionGetter;
import com.google.devtools.build.lib.vfs.Path;
import com.google.devtools.build.lib.vfs.Root;
import com.google.devtools.build.skyframe.IntVersion;
import java.io.IOException;
import java.util.Optional;
import javax.annotation.Nullable;

/**
 * Format-v2 {@link RemoteAnalysisCachingServicesSupplier} powering OSS Local/Shared Skycache when
 * {@code --experimental_local_skycache_dir} is set, and falling back to the stock in-memory store
 * when unset.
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

  @Nullable private java.nio.file.Path activeCacheDir;
  @Nullable private LocalDiskFingerprintValueStore diskStore;
  @Nullable private LocalSkycacheMetadataStore metadataStore;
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
    String cacheDirStr = options.getLocalSkycacheDir();
    if (cacheDirStr == null || cacheDirStr.isEmpty()) {
      clearLocalState();
      return null;
    }

    java.nio.file.Path cacheDir = java.nio.file.Path.of(cacheDirStr).toAbsolutePath().normalize();
    java.nio.file.Path workspaceRoot = java.nio.file.Path.of(env.getWorkspace().getPathString());
    java.nio.file.Path outputBase =
        env.getDirectories().getOutputBase() != null
            ? java.nio.file.Path.of(env.getDirectories().getOutputBase().getPathString())
            : null;
    java.nio.file.Path execRoot =
        env.getDirectories().getExecRootBase() != null
            ? java.nio.file.Path.of(env.getDirectories().getExecRoot().getPathString())
            : null;

    RemoteAnalysisCacheMode mode = options.getMode();

    try {
      ensureStoreInitialized(cacheDir);
      diskStore.abortAllStaging();
      diskStore.resetStats();

      GitContext gitCtx = LocalSkycacheWorkspaceState.inspectGitContext(workspaceRoot);
      String headCommit = gitCtx.headCommit();
      String workspacePrefix = gitCtx.workspacePrefix();
      String externalEnvHash =
          LocalSkycacheWorkspaceState.computeExternalEnvHash(workspaceRoot, env);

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

        // Refresh chunks before upload deduplication check.
        diskStore.refreshChunks();

        // C1: Namespace all invalidation records strictly by full 256-bit snapshotDigest!
        activeInvalidationStore =
            diskStore.scopedInvalidationStore(snapshotDigest, /* returnNullOnMissing= */ false);

        final String expectedDirtyHash = dirtyStateHash;
        // C3: Post-build consistency check before publishing manifest.
        UploadContext uploadCtx =
            new UploadContext(
                snapshotDigest,
                headCommit,
                workspacePrefix,
                externalEnvHash,
                clean,
                dirtyStateHash == null ? "" : dirtyStateHash,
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
                      LocalSkycacheWorkspaceState.computeExternalEnvHash(workspaceRoot, env);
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
                  // Atomically seal & publish all v3 segment packfiles BEFORE the manifest becomes
                  // visible to any reader process.
                  diskStore.flushAllSegments();
                  return true;
                });
        metadataStore.setCurrentUploadContext(uploadCtx);

        Root wsRoot = Root.fromPath(env.getDirectories().getWorkspace());
        env.setVersionGetter(new LocalSkycacheVersionGetter(wsRoot));

        env.getReporter()
            .handle(
                Event.info(
                    String.format(
                        "Local Skycache v2 upload: dir=%s baseline=%s%s snapshot=%s evalVersion=%d",
                        cacheDir,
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
                metadataStore,
                /* selectedBaseline= */ null);
        return new PreparedSession(false, IntVersion.of(evalVersion), clientId);
      }

      // Download mode: select the best compatible verified v2 baseline.
      WorkspaceDiff headDiff =
          LocalSkycacheWorkspaceState.computeDiffFromBaseline(
              workspaceRoot, headCommit, outputBase, execRoot);
      String currentDirtyHash = headDiff.isEmpty() ? null : headDiff.diffFingerprint();

      BaselineRecord baseline =
          metadataStore.selectBestBaseline(
              bazelVersion,
              configAndStarlarkHash,
              externalEnvHash,
              workspacePrefix,
              useFakeStampData,
              headCommit,
              options.getSkycacheBaselineCommit(),
              currentDirtyHash);

      if (baseline == null) {
        // M1: Explicitly disable Skycache reuse (never fall back to hitting another baseline!).
        clearLocalState();
        env.getReporter()
            .handle(
                Event.info(
                    String.format(
                        "Local Skycache v2 download: no compatible primed baseline found in %s"
                            + " (requested=%s, config=%s); falling back to local evaluation.",
                        cacheDir,
                        options.getSkycacheBaselineCommit().isEmpty()
                            ? "<auto>"
                            : options.getSkycacheBaselineCommit(),
                        configAndStarlarkHash.substring(0, 12))));
        return PreparedSession.disabledSession();
      }

      // Refresh chunks AFTER selecting the baseline manifest so any segment published immediately
      // before the selected manifest is guaranteed visible in this command.
      diskStore.refreshChunks();

      WorkspaceDiff diffFromBaseline =
          baseline.clean()
              ? LocalSkycacheWorkspaceState.computeDiffFromBaseline(
                  workspaceRoot, baseline.baseCommitSha(), outputBase, execRoot)
              : new WorkspaceDiff(
                  ImmutableSet.of(), ImmutableSet.of(), ImmutableSet.of(), baseline.dirtyStateHash());

      VersionedChanges versionedChanges = diffFromBaseline.toVersionedChanges();
      FingerprintValueStore invStore =
          diskStore.scopedInvalidationStore(
              baseline.snapshotDigest(), /* returnNullOnMissing= */ true);
      activeInvalidationStore = invStore;
      analysisCacheClient =
          new LocalSkycacheAnalysisCacheClient(
              diskStore,
              invStore,
              COMMAND_EXECUTOR,
              fingerprinter,
              versionedChanges,
              metadataStore,
              baseline);

      env.getReporter()
          .handle(
              Event.info(
                  String.format(
                      "Local Skycache v2 download: dir=%s baseline=%s snapshot=%s head=%s"
                          + " diffFiles=%d (inPlace=%d, structural=%d)",
                      cacheDir,
                      baseline
                          .baseCommitSha()
                          .substring(0, Math.min(12, baseline.baseCommitSha().length())),
                      baseline.snapshotDigest().substring(0, 12),
                      headCommit.substring(0, Math.min(12, headCommit.length())),
                      diffFromBaseline.totalChangedFiles(),
                      diffFromBaseline.modifiedInPlaceInternalPaths().size(),
                      diffFromBaseline.structuralOrUntrackedInternalPaths().size())));

      Optional<ClientId> clientId =
          Optional.of(
              new SnapshotClientId(
                  "local-v2:" + baseline.snapshotDigest() + ":" + diffFromBaseline.diffFingerprint(),
                  0));
      return new PreparedSession(false, IntVersion.of(baseline.evaluatingVersion()), clientId);
    } catch (IOException e) {
      clearLocalState();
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

  private synchronized void ensureStoreInitialized(java.nio.file.Path cacheDir) throws IOException {
    if (diskStore == null || !cacheDir.equals(activeCacheDir)) {
      if (diskStore != null) {
        diskStore.close();
      }
      diskStore = new LocalDiskFingerprintValueStore(cacheDir);
      metadataStore = new LocalSkycacheMetadataStore(diskStore.getV2Root());
      activeCacheDir = cacheDir;
    }
  }

  private void clearLocalState() {
    if (diskStore != null) {
      diskStore.abortAllStaging();
    }
    activeInvalidationStore = null;
    analysisCacheClient = null;
    metadataParams = null;
    if (metadataStore != null) {
      metadataStore.setCurrentUploadContext(null);
    }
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
    if (metadataStore != null && metadataParams != null) {
      return immediateFuture(metadataStore);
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
    clearLocalState();
    if (diskStore != null) {
      diskStore.close();
      diskStore = null;
    }
    metadataStore = null;
    activeCacheDir = null;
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
