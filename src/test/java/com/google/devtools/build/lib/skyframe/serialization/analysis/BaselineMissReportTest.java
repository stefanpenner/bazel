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

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.hash.Hashing;
import com.google.devtools.build.lib.skyframe.serialization.analysis.BaselineMissReport.State;
import com.google.devtools.build.lib.skyframe.serialization.analysis.BaselineQuery.Field;
import com.google.devtools.build.lib.skyframe.serialization.analysis.ExternalEnvHasher.ExternalEnv;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.BaselineRecord;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.UploadContext;
import com.google.testing.junit.testparameterinjector.TestParameter;
import com.google.testing.junit.testparameterinjector.TestParameterInjector;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.junit.runner.RunWith;

@RunWith(TestParameterInjector.class)
public final class BaselineMissReportTest {
  private static final String SECRET = "s3cret-one";
  private static final String OTHER_SECRET = "s3cret-two";
  private static final ExternalEnv ENV = externalEnv("lock-1", "TOKEN", SECRET);
  private static final BaselineRecord COMPATIBLE = new Baseline().build();

  @Rule public final TemporaryFolder tempFolder = new TemporaryFolder();

  @Test
  public void compatibleBaseline_hasNoMismatch() {
    assertThat(query(ENV).mismatches(COMPATIBLE)).isEmpty();
  }

  @Test
  public void eachIncompatibleField_isNamedAlone(@TestParameter Field field) {
    BaselineRecord baseline = baselineThatDiffersIn(field);

    assertThat(query(ENV).mismatches(baseline)).containsExactly(field);
    String report = report(ENV, baseline);
    assertThat(report).contains("rejected by: " + field.label + "=1\n");
    assertThat(mismatchLines(report)).hasSize(1);
    assertThat(mismatchLines(report).get(0)).startsWith(field.label);
  }

  @Test
  public void changedEnvValue_isNamedWithoutValue() {
    String report = report(externalEnv("lock-1", "TOKEN", OTHER_SECRET), COMPATIBLE);

    assertThat(mismatchLines(report)).containsExactly("externalEnv: env:TOKEN changed");
    assertHoldsNoSecret(report);
  }

  @Test
  public void addedAndRemovedEnv_areNamedWithoutValue() {
    String report = report(externalEnv("lock-1", "API_KEY", OTHER_SECRET), COMPATIBLE);

    assertThat(mismatchLines(report))
        .containsExactly("externalEnv: env:API_KEY added", "externalEnv: env:TOKEN removed");
    assertHoldsNoSecret(report);
  }

  @Test
  public void changedLockfile_isNamedWithDigests() {
    ExternalEnv current = externalEnv("lock-2", "TOKEN", SECRET);

    assertThat(mismatchLines(report(current, COMPATIBLE)))
        .containsExactly(
            "externalEnv: file:MODULE.bazel.lock %s -> %s"
                .formatted(
                    ENV.parts().get("file:MODULE.bazel.lock"),
                    current.parts().get("file:MODULE.bazel.lock")));
  }

  @Test
  public void baselineWithoutParts_isReported() {
    Baseline old = new Baseline();
    old.externalEnv = new ExternalEnv("old-hash", ImmutableSortedMap.of());

    assertThat(mismatchLines(report(ENV, old.build())))
        .containsExactly("externalEnv: the baseline does not record the parts");
  }

  @Test
  public void closest_hasFewestMismatchesThenFewestChangedPartsThenIsNewest() {
    Baseline twoFields = new Baseline("two-fields", 9);
    twoFields.bazelVersion = "other";
    twoFields.configuration = "other";
    Baseline twoParts = new Baseline("two-parts", 8);
    twoParts.externalEnv = externalEnv("lock-2", "TOKEN", OTHER_SECRET);
    Baseline older = new Baseline("older", 1);
    older.externalEnv = externalEnv("lock-2", "TOKEN", SECRET);
    Baseline newer = new Baseline("newer", 2);
    newer.externalEnv = older.externalEnv;

    String report =
        report(ENV, twoFields.build(), twoParts.build(), older.build(), newer.build());

    assertThat(report).contains("rejected by: bazelVersion=1 configuration=1 externalEnv=3\n");
    assertThat(report).contains("closest: manifest=newer ");
  }

  @Test
  public void otherStates_reportTheStateAndTheRequest(@TestParameter State state) {
    if (state == State.ALL_REJECTED) {
      return;
    }

    String report =
        BaselineMissReport.describe(state, query(ENV), ENV.parts(), ImmutableList.of());

    assertThat(report).startsWith("state=" + state + " manifests=0");
    assertThat(report).contains("requested: bazelVersion=bazel-9 configuration=config");
    assertThat(report).doesNotContain("closest");
  }

  @Test
  public void manifest_keepsPartsAndHoldsNoSecret() throws Exception {
    Path root = tempFolder.newFolder("store").toPath();
    LocalSkycacheMetadataStore store = new LocalSkycacheMetadataStore(root);
    String commit = "1".repeat(40);
    String snapshot =
        LocalSkycacheWorkspaceState.computeSnapshotDigest(commit, "", ENV.hash(), null);
    store.setCurrentUploadContext(
        new UploadContext(
            snapshot,
            commit,
            "",
            ENV.hash(),
            /* clean= */ true,
            /* dirtyStateHash= */ "",
            /* requiredBaseStoreId= */ "",
            /* requiredBaseChunkSegmentsSupplier= */ ImmutableList::of,
            /* postBuildConsistencyCheck= */ () -> true,
            /* storeLockAcquirer= */ null,
            /* preLinkAction= */ null,
            /* postPublishAction= */ null,
            ENV.parts()));
    assertThat(
            store.addTopLevelTargets(
                "inv-1",
                LocalSkycacheWorkspaceState.evaluatingVersionFromSnapshotDigest(snapshot),
                "config",
                false,
                "bazel-9",
                ImmutableList.of("//app:all"),
                ImmutableList.of()))
        .isTrue();

    assertThat(store.listBaselines().get(0).externalEnvParts()).isEqualTo(ENV.parts());
    try (var manifests = Files.list(root.resolve("metadata"))) {
      for (Path manifest : manifests.filter(Files::isRegularFile).toList()) {
        assertHoldsNoSecret(Files.readString(manifest));
      }
    }
  }

  private static void assertHoldsNoSecret(String text) {
    assertThat(text).doesNotContain(SECRET);
    assertThat(text).doesNotContain(OTHER_SECRET);
    for (String secret : ImmutableList.of(SECRET, OTHER_SECRET)) {
      assertThat(text)
          .doesNotContain(
              Hashing.sha256().hashString(secret, UTF_8).toString().substring(0, 8));
    }
  }

  private static String report(ExternalEnv current, BaselineRecord... baselines) {
    return BaselineMissReport.describe(
        State.ALL_REJECTED, query(current), current.parts(), ImmutableList.copyOf(baselines));
  }

  private static List<String> mismatchLines(String report) {
    List<String> lines = new ArrayList<>();
    for (String line : report.lines().toList()) {
      if (line.startsWith("    ")) {
        lines.add(line.trim());
      }
    }
    return lines;
  }

  private static ExternalEnv externalEnv(String lockfile, String envName, String envValue) {
    ExternalEnvHasher hasher = new ExternalEnvHasher();
    hasher.startPart("file:MODULE.bazel.lock");
    hasher.putLengthPrefixed(lockfile);
    hasher.startPart("env:" + envName);
    hasher.putLengthPrefixed(envValue);
    return hasher.finish();
  }

  private static BaselineQuery query(ExternalEnv externalEnv) {
    return new BaselineQuery(
        "bazel-9",
        "config",
        externalEnv.hash(),
        "",
        false,
        "head",
        "commit",
        null,
        "base",
        ImmutableSet.of("segment"));
  }

  private static BaselineRecord baselineThatDiffersIn(Field field) {
    Baseline baseline = new Baseline();
    switch (field) {
      case BAZEL_VERSION -> baseline.bazelVersion = "bazel-8";
      case CONFIGURATION -> baseline.configuration = "other";
      case EXTERNAL_ENV -> baseline.externalEnv = externalEnv("lock-2", "TOKEN", SECRET);
      case WORKSPACE_PREFIX -> baseline.workspacePrefix = "sub";
      case FAKE_STAMP_DATA -> baseline.useFakeStampData = true;
      case BASE_STORE -> baseline.baseSegments = ImmutableList.of("absent-segment");
      case DIRTY_STATE -> baseline.clean = false;
      case COMMIT -> baseline.commit = "other";
    }
    return baseline.build();
  }

  private static final class Baseline {
    private final String id;
    private final long createdAtMillis;
    private String bazelVersion = "bazel-9";
    private String configuration = "config";
    private ExternalEnv externalEnv = ENV;
    private String workspacePrefix = "";
    private boolean useFakeStampData = false;
    private ImmutableList<String> baseSegments = ImmutableList.of("segment");
    private boolean clean = true;
    private String commit = "commit";

    private Baseline() {
      this("manifest", 1);
    }

    private Baseline(String id, long createdAtMillis) {
      this.id = id;
      this.createdAtMillis = createdAtMillis;
    }

    private BaselineRecord build() {
      return new BaselineRecord(
          id,
          "snapshot",
          commit,
          workspacePrefix,
          externalEnv.hash(),
          clean,
          clean ? "" : "dirty",
          1L,
          configuration,
          useFakeStampData,
          bazelVersion,
          "//app:all",
          createdAtMillis,
          "base",
          baseSegments,
          externalEnv.parts());
    }
  }
}
