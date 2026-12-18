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

import static java.nio.charset.StandardCharsets.UTF_8;

import com.google.common.collect.ImmutableList;
import com.google.common.hash.Hasher;
import com.google.common.hash.Hashing;
import com.google.devtools.build.lib.skyframe.serialization.analysis.proto.TopLevelTargetsMatchStatus;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.DirectoryIteratorException;
import java.nio.file.DirectoryStream;
import java.nio.file.FileAlreadyExistsException;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.nio.file.attribute.BasicFileAttributes;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.Callable;
import java.util.function.Supplier;
import javax.annotation.Nullable;

/**
 * Format-v2 atomic, checksummed disk-backed metadata table tracking primed Skycache baselines.
 *
 * <p>Fixes M2 and C3:
 *
 * <ul>
 *   <li>Every manifest carries {@code formatVersion=2}, an explicit {@code clean=true|false}
 *       discriminator, full {@code snapshotDigest}, {@code workspacePrefix}, and a verified {@code
 *       manifestSha256} integrity digest. Truncated or missing-field manifests are rejected.
 *   <li>Upload context is captured in one immutable {@link UploadContext} record along with a
 *       post-build consistency verifier that aborts publication if the workspace mutated during
 *       priming.
 *   <li>Published via atomic {@link Files#createLink} from same-filesystem staging (no non-atomic
 *       fallback).
 * </ul>
 */
final class LocalSkycacheMetadataStore implements RemoteAnalysisMetadataWriter {

  private static final String FORMAT_VERSION = "2";

  /** Package-private hook for deterministic manifest read I/O failure testing. */
  @FunctionalInterface
  interface ManifestInputOpener {
    InputStream open(Path path) throws IOException;
  }

  /** Package-private hook for deterministic manifest attribute I/O failure testing. */
  @FunctionalInterface
  interface ManifestAttributeReader {
    BasicFileAttributes read(Path path) throws IOException;
  }

  private static volatile ManifestInputOpener manifestInputOpener = Files::newInputStream;
  private static volatile ManifestAttributeReader manifestAttributeReader =
      p -> Files.readAttributes(p, BasicFileAttributes.class, LinkOption.NOFOLLOW_LINKS);

  static void setManifestInputOpenerForTesting(@Nullable ManifestInputOpener opener) {
    manifestInputOpener = opener != null ? opener : Files::newInputStream;
  }

  static void setManifestAttributeReaderForTesting(@Nullable ManifestAttributeReader reader) {
    manifestAttributeReader =
        reader != null
            ? reader
            : p -> Files.readAttributes(p, BasicFileAttributes.class, LinkOption.NOFOLLOW_LINKS);
  }

  record BaselineRecord(
      String manifestFileId,
      String snapshotDigest,
      String baseCommitSha,
      String workspacePrefix,
      String externalEnvHash,
      boolean clean,
      String dirtyStateHash,
      long evaluatingVersion,
      String configurationHash,
      boolean useFakeStampData,
      String bazelVersion,
      String targetsCsv,
      long createdAtMillis,
      String requiredBaseStoreId,
      ImmutableList<String> requiredBaseChunkSegments) {}

  @FunctionalInterface
  interface StoreLockAcquirer {
    LocalDiskFingerprintValueStore.StoreLock acquire() throws IOException;
  }

  @FunctionalInterface
  interface ManifestIdConsumer {
    void accept(String manifestFileId) throws IOException;
  }

  record UploadContext(
      String snapshotDigest,
      String baseCommitSha,
      String workspacePrefix,
      String externalEnvHash,
      boolean clean,
      String dirtyStateHash,
      String requiredBaseStoreId,
      Supplier<ImmutableList<String>> requiredBaseChunkSegmentsSupplier,
      Callable<Boolean> postBuildConsistencyCheck,
      @Nullable StoreLockAcquirer storeLockAcquirer,
      @Nullable ManifestIdConsumer preLinkAction,
      @Nullable ManifestIdConsumer postPublishAction) {
    UploadContext(
        String snapshotDigest,
        String baseCommitSha,
        String workspacePrefix,
        String externalEnvHash,
        boolean clean,
        String dirtyStateHash,
        Callable<Boolean> postBuildConsistencyCheck) {
      this(
          snapshotDigest,
          baseCommitSha,
          workspacePrefix,
          externalEnvHash,
          clean,
          dirtyStateHash,
          "",
          ImmutableList::of,
          postBuildConsistencyCheck,
          null,
          null,
          null);
    }

    UploadContext(
        String snapshotDigest,
        String baseCommitSha,
        String workspacePrefix,
        String externalEnvHash,
        boolean clean,
        String dirtyStateHash,
        String requiredBaseStoreId,
        Supplier<ImmutableList<String>> requiredBaseChunkSegmentsSupplier,
        Callable<Boolean> postBuildConsistencyCheck) {
      this(
          snapshotDigest,
          baseCommitSha,
          workspacePrefix,
          externalEnvHash,
          clean,
          dirtyStateHash,
          requiredBaseStoreId,
          requiredBaseChunkSegmentsSupplier,
          postBuildConsistencyCheck,
          null,
          null,
          null);
    }

    UploadContext(
        String snapshotDigest,
        String baseCommitSha,
        String workspacePrefix,
        String externalEnvHash,
        boolean clean,
        String dirtyStateHash,
        String requiredBaseStoreId,
        ImmutableList<String> requiredBaseChunkSegments,
        Callable<Boolean> postBuildConsistencyCheck) {
      this(
          snapshotDigest,
          baseCommitSha,
          workspacePrefix,
          externalEnvHash,
          clean,
          dirtyStateHash,
          requiredBaseStoreId,
          () -> requiredBaseChunkSegments,
          postBuildConsistencyCheck,
          null,
          null,
          null);
    }
  }

  private final Path metaDir;
  @Nullable private final Path tmpDir;
  private final boolean readOnly;
  @Nullable private final Path expectedRoot;
  @Nullable private final Path forbiddenBase;

  @Nullable private volatile UploadContext currentUploadContext;
  @Nullable private volatile byte[] stagedReverseIndex;
  private volatile String reverseIndexFlagsHash = "";
  private volatile String reverseIndexOutputPath = "";
  private volatile boolean reverseIndexWorkspaceComplete = false;

  void setReverseIndexFlagsHash(String flagsHash) {
    this.reverseIndexFlagsHash = flagsHash != null ? flagsHash : "";
  }

  void setReverseIndexOutputPath(@Nullable String outputPath) {
    this.reverseIndexOutputPath = outputPath != null ? outputPath : "";
  }

  void setReverseIndexWorkspaceComplete(boolean workspaceComplete) {
    this.reverseIndexWorkspaceComplete = workspaceComplete;
  }

  @Override
  public String getReverseIndexOutputPath() {
    return reverseIndexOutputPath;
  }

  @Override
  public boolean isReverseIndexWorkspaceComplete() {
    return reverseIndexWorkspaceComplete;
  }

  @Override
  public boolean wantsReverseIndex() {
    return !readOnly && currentUploadContext != null;
  }

  @Override
  public String getReverseIndexBaselineSha() {
    UploadContext ctx = currentUploadContext;
    return ctx != null ? ctx.baseCommitSha() : "";
  }

  @Override
  public String getReverseIndexFlagsHash() {
    return reverseIndexFlagsHash;
  }

  @Override
  public void stageReverseIndex(byte[] skr1Bytes) {
    this.stagedReverseIndex = skr1Bytes;
  }

  @Nullable
  byte[] consumeStagedReverseIndex() {
    byte[] b = this.stagedReverseIndex;
    this.stagedReverseIndex = null;
    return b;
  }

  LocalSkycacheMetadataStore(Path v2Root) throws IOException {
    this(v2Root, /* readOnly= */ false, /* expectedRoot= */ null, /* forbiddenBase= */ null);
  }

  LocalSkycacheMetadataStore(
      Path v2Root, Path expectedRoot, @Nullable Path forbiddenBase) throws IOException {
    this(v2Root, /* readOnly= */ false, expectedRoot, forbiddenBase);
  }

  /**
   * Opens a strictly read-only view of {@code v2Root/metadata}. Never creates directories or writes
   * files under {@code v2Root}.
   */
  static LocalSkycacheMetadataStore openReadOnly(Path v2Root) {
    try {
      return new LocalSkycacheMetadataStore(
          v2Root, /* readOnly= */ true, /* expectedRoot= */ null, /* forbiddenBase= */ null);
    } catch (IOException impossible) {
      throw new AssertionError("Read-only metadata store should not perform I/O on open", impossible);
    }
  }

  private LocalSkycacheMetadataStore(
      Path v2Root, boolean readOnly, @Nullable Path expectedRoot, @Nullable Path forbiddenBase)
      throws IOException {
    this.metaDir = v2Root.resolve("metadata");
    this.readOnly = readOnly;
    this.expectedRoot = readOnly ? null : (expectedRoot != null ? expectedRoot : v2Root);
    this.forbiddenBase = readOnly ? null : forbiddenBase;
    if (readOnly) {
      this.tmpDir = null;
    } else {
      this.tmpDir = v2Root.resolve("tmp");
      validateWritableDirectories();
    }
  }

  void validateWritableDirectories() throws IOException {
    if (readOnly || tmpDir == null || expectedRoot == null) {
      return;
    }
    LocalDiskFingerprintValueStore.ensureWritableContainedDirectory(
        metaDir, expectedRoot, forbiddenBase);
    LocalDiskFingerprintValueStore.ensureWritableContainedDirectory(
        tmpDir, expectedRoot, forbiddenBase);
  }

  @Override
  public boolean failBuildOnWriteFailure() {
    return true;
  }

  void setCurrentUploadContext(@Nullable UploadContext ctx) {
    this.currentUploadContext = ctx;
  }

  @Override
  public boolean addTopLevelTargets(
      String invocationId,
      long evaluatingVersion,
      String configurationHash,
      boolean useFakeStampData,
      String blazeVersion,
      Collection<String> targets,
      Collection<String> configFlags)
      throws IOException {
    if (!reverseIndexOutputPath.isEmpty()) {
      // Rdeps-only staging mode already wrote SKR1 directly to `reverseIndexOutputPath`; skip
      // SKY5 manifest publication and chunk GC.
      return true;
    }
    if (readOnly || tmpDir == null) {
      throw new IOException("Cannot publish baseline manifest to read-only metadata store");
    }
    UploadContext ctx = currentUploadContext;
    if (ctx == null) {
      return false;
    }

    // Hold cross-process v5/gc.lock across [consistency check + segment flush -> manifest
    // publication -> optional compaction] so concurrent pruning can never delete inv/S before
    // manifest S is durably linked.
    try (LocalDiskFingerprintValueStore.StoreLock ignored =
        ctx.storeLockAcquirer() != null ? ctx.storeLockAcquirer().acquire() : null) {
      // C3: Verify the workspace snapshot did not mutate between pre-analysis capture and upload
      // completion. Abort publication if any file or HEAD changed.
      try {
        if (!Boolean.TRUE.equals(ctx.postBuildConsistencyCheck().call())) {
          return false;
        }
      } catch (Exception e) {
        throw new IOException("Post-build snapshot consistency check failed: " + e.getMessage(), e);
      }

      // Revalidate writable directories immediately before publication to defend against post-open
      // symlink replacement on a persistent Bazel server.
      validateWritableDirectories();

      String targetsCsv = String.join(",", targets);
      long createdAt = System.currentTimeMillis();
      String requiredBaseStoreId = ctx.requiredBaseStoreId();
      ImmutableList<String> requiredBaseSegments =
          requiredBaseStoreId.isEmpty()
              ? ImmutableList.of()
              : ctx.requiredBaseChunkSegmentsSupplier().get();
      String requiredBaseSegmentsCsv = String.join(",", requiredBaseSegments);
      String manifestSha =
          computeManifestChecksum(
              ctx.snapshotDigest(),
              ctx.baseCommitSha(),
              ctx.workspacePrefix(),
              ctx.externalEnvHash(),
              ctx.clean(),
              ctx.dirtyStateHash(),
              evaluatingVersion,
              configurationHash,
              useFakeStampData,
              blazeVersion,
              targetsCsv,
              createdAt,
              requiredBaseStoreId,
              requiredBaseSegmentsCsv);

      Properties props = new Properties();
      props.setProperty("formatVersion", FORMAT_VERSION);
      props.setProperty("invocationId", invocationId);
      props.setProperty("snapshotDigest", ctx.snapshotDigest());
      props.setProperty("baseCommitSha", ctx.baseCommitSha());
      props.setProperty("workspacePrefix", ctx.workspacePrefix());
      props.setProperty("externalEnvHash", ctx.externalEnvHash());
      props.setProperty("clean", Boolean.toString(ctx.clean()));
      props.setProperty("dirtyStateHash", ctx.dirtyStateHash());
      props.setProperty("evaluatingVersion", Long.toString(evaluatingVersion));
      props.setProperty("configurationHash", configurationHash);
      props.setProperty("useFakeStampData", Boolean.toString(useFakeStampData));
      props.setProperty("bazelVersion", blazeVersion);
      props.setProperty("targets", targetsCsv);
      props.setProperty("createdAtMillis", Long.toString(createdAt));
      if (!requiredBaseStoreId.isEmpty()) {
        props.setProperty("requiredBaseStoreId", requiredBaseStoreId);
        props.setProperty("requiredBaseChunkSegments", requiredBaseSegmentsCsv);
      }
      props.setProperty("manifestSha256", manifestSha);

      String manifestFileId =
          computeManifestFileId(
              ctx.snapshotDigest(), configurationHash, useFakeStampData, blazeVersion, manifestSha);
      String filename = manifestFileId + ".manifest";
      Path target = metaDir.resolve(filename);
      Path tmp = tmpDir.resolve("meta." + UUID.randomUUID() + ".tmp");
      try {
        ByteArrayOutputStream encoded = new ByteArrayOutputStream();
        props.store(encoded, "OSS Local Analysis Cache Baseline Manifest");
        byte[] bytes = encoded.toByteArray();
        try (FileChannel ch =
            FileChannel.open(
                tmp, StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
          ByteBuffer src = ByteBuffer.wrap(bytes);
          while (src.hasRemaining()) {
            ch.write(src);
          }
          ch.force(/* metaData= */ true);
        }
        validateWritableDirectories();
        if (ctx.preLinkAction() != null) {
          ctx.preLinkAction().accept(manifestFileId);
        }
        try {
          Files.createLink(target, tmp);
          LocalDiskFingerprintValueStore.syncDirectoryRequired(metaDir);
        } catch (FileAlreadyExistsException ignoredExists) {
          // Identical content-addressed manifest already published.
        }
        if (ctx.postPublishAction() != null) {
          ctx.postPublishAction().accept(manifestFileId);
        }
        return true;
      } finally {
        try {
          Files.deleteIfExists(tmp);
        } catch (IOException ignoredCleanup) {
        }
      }
    }
  }

  record PruneResult(
      int prunedCount, Set<String> retainedSnapshotDigests, Set<String> retainedManifestIds) {}

  private record ManifestGroupKey(
      String bazelVersion,
      String configurationHash,
      String externalEnvHash,
      String workspacePrefix,
      boolean useFakeStampData) {}

  private static boolean isEligibleManifestFileOrThrow(Path p) throws IOException {
    BasicFileAttributes attrs = manifestAttributeReader.read(p);
    return !attrs.isSymbolicLink() && attrs.isRegularFile();
  }

  /**
   * Retains at most {@code retainPerConfig} newest verified baseline manifests per typed {@link
   * ManifestGroupKey} and deletes older excess manifests. Aborts immediately with {@link
   * IOException} if any manifest attribute lookup, manifest read, or directory sync fails, and
   * unconditionally syncs {@code metaDir} before returning retained snapshots so retries after a
   * prior failed sync cannot bypass the durability barrier.
   */
  PruneResult pruneExcessManifests(int retainPerConfig) throws IOException {
    if (readOnly || tmpDir == null) {
      throw new IOException("Cannot prune manifests in read-only metadata store");
    }
    validateWritableDirectories();

    record ManifestFile(Path path, BaselineRecord record) {}
    Map<ManifestGroupKey, List<ManifestFile>> byConfig = new HashMap<>();
    Set<String> allSnaps = new HashSet<>();
    Set<String> allManifestIds = new HashSet<>();
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(metaDir, "*.manifest")) {
      for (Path p : stream) {
        // Fail closed on any attribute I/O error so a transient stat error never omits a live
        // manifest from retainedSnapshots.
        if (!isEligibleManifestFileOrThrow(p)) {
          continue;
        }
        // Fail closed on any I/O error reading a manifest so we never omit a live snapshot.
        BaselineRecord rec = readVerifiedManifestOrThrowIo(p);
        if (rec == null) {
          continue;
        }
        allSnaps.add(rec.snapshotDigest());
        allManifestIds.add(rec.manifestFileId());
        ManifestGroupKey groupKey =
            new ManifestGroupKey(
                rec.bazelVersion(),
                rec.configurationHash(),
                rec.externalEnvHash(),
                rec.workspacePrefix(),
                rec.useFakeStampData());
        byConfig.computeIfAbsent(groupKey, unused -> new ArrayList<>()).add(new ManifestFile(p, rec));
      }
    } catch (DirectoryIteratorException e) {
      throw e.getCause();
    }

    if (retainPerConfig <= 0) {
      LocalDiskFingerprintValueStore.syncDirectoryRequired(metaDir);
      return new PruneResult(0, allSnaps, allManifestIds);
    }

    int pruned = 0;
    Set<String> retainedSnaps = new HashSet<>();
    Set<String> retainedManifestIds = new HashSet<>();
    for (List<ManifestFile> group : byConfig.values()) {
      group.sort(
          Comparator.comparingLong((ManifestFile mf) -> mf.record().createdAtMillis())
              .reversed()
              .thenComparing(mf -> mf.path().getFileName().toString()));
      for (int i = 0; i < group.size(); i++) {
        ManifestFile mf = group.get(i);
        if (i < retainPerConfig) {
          retainedSnaps.add(mf.record().snapshotDigest());
          retainedManifestIds.add(mf.record().manifestFileId());
        } else {
          if (Files.deleteIfExists(mf.path())) {
            pruned++;
          }
        }
      }
    }
    // Unconditionally sync metaDir even when pruned == 0 so a retry after an earlier failed
    // metaDir sync cannot authorize destructive invalidation pruning before prior unlinks are
    // durable.
    LocalDiskFingerprintValueStore.syncDirectoryRequired(metaDir);
    return new PruneResult(pruned, retainedSnaps, retainedManifestIds);
  }

  /**
   * Strictly lists all verified baseline manifests in {@code metadata/}, failing closed with {@link
   * IOException} on any directory, attribute, or read error.
   */
  List<BaselineRecord> listBaselinesStrict() throws IOException {
    List<BaselineRecord> records = new ArrayList<>();
    if (!Files.isDirectory(metaDir, LinkOption.NOFOLLOW_LINKS)) {
      return records;
    }
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(metaDir, "*.manifest")) {
      for (Path p : stream) {
        if (!isEligibleManifestFileOrThrow(p)) {
          continue;
        }
        BaselineRecord rec = readVerifiedManifestOrThrowIo(p);
        if (rec != null) {
          records.add(rec);
        }
      }
    } catch (DirectoryIteratorException e) {
      throw e.getCause();
    }
    return records;
  }

  /**
   * Returns whether the exact manifest file {@code <manifestFileId>.manifest} currently exists as a
   * regular non-symlink file in {@code metadata/}.
   */
  boolean manifestExists(String manifestFileId) {
    if (!isValidHexId(manifestFileId)) {
      return false;
    }
    Path p = metaDir.resolve(manifestFileId + ".manifest");
    try {
      return isEligibleManifestFileOrThrow(p);
    } catch (IOException ignored) {
      return false;
    }
  }

  /**
   * Prunes all manifests whose exact {@link BaselineRecord#manifestFileId()} is NOT in {@code
   * keepManifestIds} and unconditionally syncs {@code metaDir} before returning. Fails closed on
   * any attribute or read I/O error so chunk GC can never delete chunks referenced by an unreadable
   * or unexpected manifest.
   */
  PruneResult pruneManifestsExceptIds(Set<String> keepManifestIds) throws IOException {
    if (readOnly || tmpDir == null) {
      throw new IOException("Cannot prune manifests in read-only metadata store");
    }
    validateWritableDirectories();

    List<Path> toDelete = new ArrayList<>();
    Set<String> retainedSnaps = new HashSet<>();
    Set<String> retainedManifestIds = new HashSet<>();
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(metaDir, "*.manifest")) {
      for (Path p : stream) {
        if (!isEligibleManifestFileOrThrow(p)) {
          continue;
        }
        BaselineRecord rec = readVerifiedManifestOrThrowIo(p);
        if (rec == null) {
          continue;
        }
        if (keepManifestIds.contains(rec.manifestFileId())) {
          retainedSnaps.add(rec.snapshotDigest());
          retainedManifestIds.add(rec.manifestFileId());
        } else {
          toDelete.add(p);
        }
      }
    } catch (DirectoryIteratorException e) {
      throw e.getCause();
    }

    int pruned = 0;
    for (Path p : toDelete) {
      if (Files.deleteIfExists(p)) {
        pruned++;
      }
    }
    // Unconditionally sync metaDir before authorizing chunk GC and inv/ directory pruning.
    LocalDiskFingerprintValueStore.syncDirectoryRequired(metaDir);
    return new PruneResult(pruned, retainedSnaps, retainedManifestIds);
  }

  /** Lists all verified baseline manifests in {@code metadata/}. */
  List<BaselineRecord> listBaselines() {
    List<BaselineRecord> records = new ArrayList<>();
    if (!Files.isDirectory(metaDir, LinkOption.NOFOLLOW_LINKS)) {
      return records;
    }
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(metaDir, "*.manifest")) {
      for (Path p : stream) {
        try {
          if (!isEligibleManifestFileOrThrow(p)) {
            continue;
          }
        } catch (IOException ignored) {
          continue;
        }
        BaselineRecord rec = tryReadVerifiedManifest(p);
        if (rec != null) {
          records.add(rec);
        }
      }
    } catch (IOException | DirectoryIteratorException | UncheckedIOException ignored) {
    }
    return records;
  }

  @Nullable
  private static BaselineRecord tryReadVerifiedManifest(Path path) {
    try {
      return readVerifiedManifestOrThrowIo(path);
    } catch (IOException ignored) {
      return null;
    }
  }

  @Nullable
  private static BaselineRecord readVerifiedManifestOrThrowIo(Path path) throws IOException {
    Properties props = new Properties();
    try (InputStream in = manifestInputOpener.open(path)) {
      props.load(in);
    } catch (IllegalArgumentException ignored) {
      return null;
    }
    try {

      // M2: Require formatVersion=2 and EVERY mandatory identity field (no silent defaults!).
      if (!FORMAT_VERSION.equals(props.getProperty("formatVersion"))) {
        return null;
      }
      String snapshotDigest = requireField(props, "snapshotDigest");
      String baseCommitSha = requireField(props, "baseCommitSha");
      String workspacePrefix = props.getProperty("workspacePrefix");
      String externalEnvHash = requireField(props, "externalEnvHash");
      String cleanStr = requireField(props, "clean");
      String dirtyStateHash = props.getProperty("dirtyStateHash");
      String evalVerStr = requireField(props, "evaluatingVersion");
      String configHash = requireField(props, "configurationHash");
      String fakeStampStr = requireField(props, "useFakeStampData");
      String bazelVersion = requireField(props, "bazelVersion");
      String targetsCsv = props.getProperty("targets");
      String createdAtStr = requireField(props, "createdAtMillis");
      String expectedSha = requireField(props, "manifestSha256");
      String requiredBaseStoreId = props.getProperty("requiredBaseStoreId", "");
      String requiredBaseSegmentsCsv = props.getProperty("requiredBaseChunkSegments", "");
      if (snapshotDigest == null
          || baseCommitSha == null
          || workspacePrefix == null
          || externalEnvHash == null
          || cleanStr == null
          || dirtyStateHash == null
          || evalVerStr == null
          || configHash == null
          || fakeStampStr == null
          || bazelVersion == null
          || targetsCsv == null
          || createdAtStr == null
          || expectedSha == null) {
        return null;
      }

      Boolean cleanObj = parseStrictBoolean(cleanStr);
      Boolean fakeStampObj = parseStrictBoolean(fakeStampStr);
      if (cleanObj == null || fakeStampObj == null) {
        return null;
      }
      boolean clean = cleanObj;
      if (clean && !dirtyStateHash.isEmpty()) {
        return null;
      }
      if (!clean && dirtyStateHash.isEmpty()) {
        return null;
      }
      if (requiredBaseStoreId.isEmpty() && !requiredBaseSegmentsCsv.isEmpty()) {
        return null;
      }
      long evalVersion = Long.parseLong(evalVerStr);
      boolean useFakeStampData = fakeStampObj;
      long createdAt = Long.parseLong(createdAtStr);

      // Verify manifest integrity checksum.
      String actualSha =
          computeManifestChecksum(
              snapshotDigest,
              baseCommitSha,
              workspacePrefix,
              externalEnvHash,
              clean,
              dirtyStateHash,
              evalVersion,
              configHash,
              useFakeStampData,
              bazelVersion,
              targetsCsv,
              createdAt,
              requiredBaseStoreId,
              requiredBaseSegmentsCsv);
      if (!actualSha.equals(expectedSha)) {
        return null;
      }

      // Re-verify snapshotDigest and derived evaluatingVersion match declared identity tuple.
      String recomputedSnapshot =
          LocalSkycacheWorkspaceState.computeSnapshotDigest(
              baseCommitSha, workspacePrefix, externalEnvHash, clean ? null : dirtyStateHash);
      if (!recomputedSnapshot.equals(snapshotDigest)) {
        return null;
      }
      long recomputedEvalVersion =
          LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snapshotDigest);
      if (recomputedEvalVersion != evalVersion) {
        return null;
      }

      ImmutableList.Builder<String> segBuilder = ImmutableList.builder();
      if (!requiredBaseSegmentsCsv.isEmpty()) {
        for (String seg : requiredBaseSegmentsCsv.split(",", -1)) {
          if (seg.isEmpty()) {
            return null;
          }
          segBuilder.add(seg);
        }
      }

      String manifestFileId =
          computeManifestFileId(
              snapshotDigest, configHash, useFakeStampData, bazelVersion, actualSha);
      return new BaselineRecord(
          manifestFileId,
          snapshotDigest,
          baseCommitSha,
          workspacePrefix,
          externalEnvHash,
          clean,
          dirtyStateHash,
          evalVersion,
          configHash,
          useFakeStampData,
          bazelVersion,
          targetsCsv,
          createdAt,
          requiredBaseStoreId,
          segBuilder.build());
    } catch (IllegalArgumentException ignored) {
      return null;
    }
  }

  static String computeManifestFileId(
      String snapshotDigest,
      String configurationHash,
      boolean useFakeStampData,
      String bazelVersion,
      String manifestSha) {
    return Hashing.sha256()
        .hashString(
            snapshotDigest
                + "|"
                + configurationHash
                + "|"
                + useFakeStampData
                + "|"
                + bazelVersion
                + "|"
                + manifestSha,
            UTF_8)
        .toString();
  }

  private static boolean isValidHexId(String id) {
    if (id == null || id.length() != 64) {
      return false;
    }
    for (int i = 0; i < id.length(); i++) {
      char c = id.charAt(i);
      if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) {
        return false;
      }
    }
    return true;
  }

  @Nullable
  private static Boolean parseStrictBoolean(String val) {
    if ("true".equals(val)) {
      return Boolean.TRUE;
    }
    if ("false".equals(val)) {
      return Boolean.FALSE;
    }
    return null;
  }

  @Nullable
  private static String requireField(Properties props, String key) {
    String val = props.getProperty(key);
    return (val == null || val.isEmpty()) ? null : val;
  }

  private static String computeManifestChecksum(
      String snapshotDigest,
      String baseCommitSha,
      String workspacePrefix,
      String externalEnvHash,
      boolean clean,
      String dirtyStateHash,
      long evaluatingVersion,
      String configurationHash,
      boolean useFakeStampData,
      String bazelVersion,
      String targetsCsv,
      long createdAtMillis,
      String requiredBaseStoreId,
      String requiredBaseSegmentsCsv) {
    Hasher h = Hashing.sha256().newHasher();
    putField(h, FORMAT_VERSION);
    putField(h, snapshotDigest);
    putField(h, baseCommitSha);
    putField(h, workspacePrefix);
    putField(h, externalEnvHash);
    h.putBoolean(clean);
    putField(h, dirtyStateHash);
    h.putLong(evaluatingVersion);
    putField(h, configurationHash);
    h.putBoolean(useFakeStampData);
    putField(h, bazelVersion);
    putField(h, targetsCsv);
    h.putLong(createdAtMillis);
    if (!requiredBaseStoreId.isEmpty()) {
      putField(h, "requiredBaseStoreId");
      putField(h, requiredBaseStoreId);
      putField(h, "requiredBaseChunkSegments");
      putField(h, requiredBaseSegmentsCsv);
    }
    return h.hash().toString();
  }

  private static void putField(Hasher h, String s) {
    byte[] b = s.getBytes(UTF_8);
    h.putInt(b.length).putBytes(b);
  }

  @Nullable
  BaselineRecord selectBestBaseline(
      String bazelVersion,
      String configurationHash,
      String externalEnvHash,
      String workspacePrefix,
      boolean useFakeStampData,
      String currentHeadCommit,
      String requestedBaselineCommit,
      @Nullable String currentDirtyHash) {
    return selectBestBaseline(
        listBaselines(),
        bazelVersion,
        configurationHash,
        externalEnvHash,
        workspacePrefix,
        useFakeStampData,
        currentHeadCommit,
        requestedBaselineCommit,
        currentDirtyHash,
        /* activeBaseStoreId= */ "");
  }

  @Nullable
  static BaselineRecord selectBestBaseline(
      List<BaselineRecord> candidates,
      String bazelVersion,
      String configurationHash,
      String externalEnvHash,
      String workspacePrefix,
      boolean useFakeStampData,
      String currentHeadCommit,
      String requestedBaselineCommit,
      @Nullable String currentDirtyHash) {
    return selectBestBaseline(
        candidates,
        bazelVersion,
        configurationHash,
        externalEnvHash,
        workspacePrefix,
        useFakeStampData,
        currentHeadCommit,
        requestedBaselineCommit,
        currentDirtyHash,
        /* activeBaseStoreId= */ "");
  }

  @Nullable
  static BaselineRecord selectBestBaseline(
      List<BaselineRecord> candidates,
      String bazelVersion,
      String configurationHash,
      String externalEnvHash,
      String workspacePrefix,
      boolean useFakeStampData,
      String currentHeadCommit,
      String requestedBaselineCommit,
      @Nullable String currentDirtyHash,
      String activeBaseStoreId) {
    return selectBestBaseline(
        candidates,
        bazelVersion,
        configurationHash,
        externalEnvHash,
        workspacePrefix,
        useFakeStampData,
        currentHeadCommit,
        requestedBaselineCommit,
        currentDirtyHash,
        activeBaseStoreId,
        ImmutableList.of());
  }

  @Nullable
  static BaselineRecord selectBestBaseline(
      List<BaselineRecord> candidates,
      String bazelVersion,
      String configurationHash,
      String externalEnvHash,
      String workspacePrefix,
      boolean useFakeStampData,
      String currentHeadCommit,
      String requestedBaselineCommit,
      @Nullable String currentDirtyHash,
      String activeBaseStoreId,
      Collection<String> activeBaseChunkSegments) {
    List<BaselineRecord> ranked =
        rankCompatibleBaselines(
            candidates,
            bazelVersion,
            configurationHash,
            externalEnvHash,
            workspacePrefix,
            useFakeStampData,
            currentHeadCommit,
            requestedBaselineCommit,
            currentDirtyHash,
            activeBaseStoreId,
            activeBaseChunkSegments);
    return ranked.isEmpty() ? null : ranked.get(0);
  }

  /**
   * Filters and ranks compatible baseline manifests across local and read-only base layers.
   *
   * <p>Any delta manifest recording a non-empty {@code requiredBaseStoreId} is only compatible when
   * {@code activeBaseStoreId} matches it AND {@code activeBaseChunkSegments} contains every chunk
   * segment filename recorded in {@code requiredBaseChunkSegments}. This guarantees safety across
   * base rotation, base omission, and rollback to an older snapshot of the same store.
   */
  static List<BaselineRecord> rankCompatibleBaselines(
      List<BaselineRecord> candidates,
      String bazelVersion,
      String configurationHash,
      String externalEnvHash,
      String workspacePrefix,
      boolean useFakeStampData,
      String currentHeadCommit,
      String requestedBaselineCommit,
      @Nullable String currentDirtyHash,
      String activeBaseStoreId,
      Collection<String> activeBaseChunkSegments) {
    Set<String> availableBaseSegs = new HashSet<>(activeBaseChunkSegments);
    List<BaselineRecord> compatible = new ArrayList<>();
    for (BaselineRecord rec : candidates) {
      if (!rec.bazelVersion().equals(bazelVersion)) {
        continue;
      }
      if (!rec.configurationHash().equals(configurationHash)) {
        continue;
      }
      if (!rec.externalEnvHash().equals(externalEnvHash)) {
        continue;
      }
      if (!rec.workspacePrefix().equals(workspacePrefix)) {
        continue;
      }
      if (rec.useFakeStampData() != useFakeStampData) {
        continue;
      }
      if (!rec.requiredBaseStoreId().isEmpty()) {
        if (!rec.requiredBaseStoreId().equals(activeBaseStoreId)
            || !availableBaseSegs.containsAll(rec.requiredBaseChunkSegments())) {
          continue;
        }
      }
      if (!rec.clean()) {
        // Dirty baselines may ONLY match if the reader has the exact same dirty state hash!
        if (currentDirtyHash == null || !rec.dirtyStateHash().equals(currentDirtyHash)) {
          continue;
        }
      }
      if (!requestedBaselineCommit.isEmpty()
          && !rec.baseCommitSha().equals(requestedBaselineCommit)) {
        continue;
      }
      compatible.add(rec);
    }

    compatible.sort(
        Comparator.comparingInt(
                (BaselineRecord r) -> r.baseCommitSha().equals(currentHeadCommit) ? 0 : 1)
            .thenComparingInt(
                (BaselineRecord r) ->
                    (!r.clean()
                            && currentDirtyHash != null
                            && r.dirtyStateHash().equals(currentDirtyHash))
                        ? 0
                        : 1)
            .thenComparing(Comparator.comparingLong(BaselineRecord::createdAtMillis).reversed()));
    return compatible;
  }

  static LookupTopLevelTargetsResult verifySelectedBaseline(
      @Nullable BaselineRecord selectedBaseline,
      long evaluatingVersion,
      String configurationHash,
      boolean useFakeStampData,
      String bazelVersion) {
    if (selectedBaseline == null) {
      return new LookupTopLevelTargetsResult(
          TopLevelTargetsMatchStatus.MATCH_STATUS_NO_MATCH,
          "Local Skycache: no compatible primed baseline selected.");
    }
    if (selectedBaseline.evaluatingVersion() == evaluatingVersion
        && selectedBaseline.configurationHash().equals(configurationHash)
        && selectedBaseline.useFakeStampData() == useFakeStampData
        && selectedBaseline.bazelVersion().equals(bazelVersion)) {
      return new LookupTopLevelTargetsResult(
          TopLevelTargetsMatchStatus.MATCH_STATUS_MATCH,
          String.format(
              "Local Skycache v2 matched primed baseline commit=%s snapshot=%s targets=[%s]",
              selectedBaseline.baseCommitSha(),
              selectedBaseline.snapshotDigest().substring(0, 12),
              selectedBaseline.targetsCsv()));
    }
    return new LookupTopLevelTargetsResult(
        TopLevelTargetsMatchStatus.MATCH_STATUS_NO_MATCH,
        "Local Skycache: selected baseline does not match invocation parameters.");
  }
}
