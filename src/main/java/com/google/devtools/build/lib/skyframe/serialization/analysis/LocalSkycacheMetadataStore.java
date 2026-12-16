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
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.List;
import java.util.Properties;
import java.util.UUID;
import java.util.concurrent.Callable;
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

  record BaselineRecord(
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
      long createdAtMillis) {}

  record UploadContext(
      String snapshotDigest,
      String baseCommitSha,
      String workspacePrefix,
      String externalEnvHash,
      boolean clean,
      String dirtyStateHash,
      Callable<Boolean> postBuildConsistencyCheck) {}

  private final Path metaDir;
  private final Path tmpDir;

  @Nullable private volatile UploadContext currentUploadContext;

  LocalSkycacheMetadataStore(Path v2Root) throws IOException {
    this.metaDir = v2Root.resolve("metadata");
    this.tmpDir = v2Root.resolve("tmp");
    Files.createDirectories(metaDir);
    Files.createDirectories(tmpDir);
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
    UploadContext ctx = currentUploadContext;
    if (ctx == null) {
      return false;
    }

    // C3: Verify the workspace snapshot did not mutate between pre-analysis capture and upload
    // completion. Abort publication if any file or HEAD changed.
    try {
      if (!Boolean.TRUE.equals(ctx.postBuildConsistencyCheck().call())) {
        return false;
      }
    } catch (Exception e) {
      throw new IOException("Post-build snapshot consistency check failed: " + e.getMessage(), e);
    }

    String targetsCsv = String.join(",", targets);
    long createdAt = System.currentTimeMillis();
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
            createdAt);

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
    props.setProperty("manifestSha256", manifestSha);

    String filename =
        Hashing.sha256()
            .hashString(
                ctx.snapshotDigest()
                    + "|"
                    + configurationHash
                    + "|"
                    + useFakeStampData
                    + "|"
                    + blazeVersion
                    + "|"
                    + manifestSha,
                UTF_8)
            .toString()
            + ".manifest";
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
      try {
        Files.createLink(target, tmp);
      } catch (FileAlreadyExistsException ignored) {
        // Identical content-addressed manifest already published.
      }
      return true;
    } finally {
      try {
        Files.deleteIfExists(tmp);
      } catch (IOException ignored) {
      }
    }
  }

  /** Lists all verified baseline manifests in {@code metadata/}. */
  List<BaselineRecord> listBaselines() {
    List<BaselineRecord> records = new ArrayList<>();
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(metaDir, "*.manifest")) {
      for (Path p : stream) {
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
    try (InputStream in = Files.newInputStream(path)) {
      Properties props = new Properties();
      props.load(in);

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
              createdAt);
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

      return new BaselineRecord(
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
          createdAt);
    } catch (IOException | IllegalArgumentException ignored) {
      return null;
    }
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
      long createdAtMillis) {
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
    List<BaselineRecord> compatible = new ArrayList<>();
    for (BaselineRecord rec : listBaselines()) {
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

    if (compatible.isEmpty()) {
      return null;
    }

    compatible.sort(
        Comparator.comparingInt(
                (BaselineRecord r) -> r.baseCommitSha().equals(currentHeadCommit) ? 0 : 1)
            .thenComparing(Comparator.comparingLong(BaselineRecord::createdAtMillis).reversed()));
    return compatible.get(0);
  }

  LookupTopLevelTargetsResult verifySelectedBaseline(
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
