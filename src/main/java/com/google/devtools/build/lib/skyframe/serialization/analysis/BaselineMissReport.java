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

import static com.google.common.collect.ImmutableList.toImmutableList;
import static java.util.Comparator.comparing;
import static java.util.Comparator.comparingInt;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.Sets;
import com.google.devtools.build.lib.skyframe.serialization.analysis.BaselineQuery.Field;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.BaselineRecord;
import java.util.EnumMap;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;

/**
 * Explains why no baseline serves an invocation: what it requires, the closest baseline, and what
 * differs.
 *
 * <p>The report names environment variables. It never holds their values, or digests of them.
 */
final class BaselineMissReport {

  /** The step of the baseline selection that failed. */
  enum State {
    NO_MANIFESTS,
    ALL_REJECTED,
    DIFF_FAILED,
    STORE_CHANGED,
    INVALIDATION_DATA_MISSING
  }

  private static final int HASH_CHARS = 12;

  static String describe(
      State state,
      BaselineQuery query,
      ImmutableSortedMap<String, String> envParts,
      List<BaselineRecord> baselines) {
    StringBuilder report = new StringBuilder();
    report.append(
        String.format(
            "state=%s manifests=%d%n"
                + "  requested: bazelVersion=%s configuration=%s externalEnv=%s"
                + " workspacePrefix='%s' useFakeStampData=%s commit=%s dirtyState=%s",
            state,
            baselines.size(),
            query.bazelVersion(),
            shorten(query.configurationHash()),
            shorten(query.externalEnvHash()),
            query.workspacePrefix(),
            query.useFakeStampData(),
            query.requestedCommit().isEmpty() ? "<auto>" : shorten(query.requestedCommit()),
            query.dirtyHash() == null ? "<not compared>" : shorten(query.dirtyHash())));
    if (state != State.ALL_REJECTED) {
      return report.toString();
    }

    EnumMap<Field, Integer> rejections = new EnumMap<>(Field.class);
    for (BaselineRecord baseline : baselines) {
      query.mismatches(baseline).forEach(field -> rejections.merge(field, 1, Integer::sum));
    }
    report.append(String.format("%n  rejected by:"));
    rejections.forEach((field, count) -> report.append(" " + field.label + "=" + count));

    BaselineRecord closest = closest(query, envParts, baselines);
    report.append(
        String.format(
            "%n  closest: manifest=%s commit=%s",
            shorten(closest.manifestFileId()), shorten(closest.baseCommitSha())));
    for (Field field : query.mismatches(closest)) {
      for (String line : describeMismatch(field, query, envParts, closest)) {
        report.append(String.format("%n    %s", line));
      }
    }
    return report.toString();
  }

  private static BaselineRecord closest(
      BaselineQuery query,
      ImmutableSortedMap<String, String> envParts,
      List<BaselineRecord> baselines) {
    return baselines.stream()
        .min(
            comparingInt((BaselineRecord b) -> query.mismatches(b).size())
                .thenComparingInt(b -> changedParts(b.externalEnvParts(), envParts).size())
                .thenComparing(comparing(BaselineRecord::createdAtMillis).reversed()))
        .orElseThrow();
  }

  private static ImmutableList<String> describeMismatch(
      Field field,
      BaselineQuery query,
      ImmutableSortedMap<String, String> envParts,
      BaselineRecord baseline) {
    return switch (field) {
      case BAZEL_VERSION -> changed(field, baseline.bazelVersion(), query.bazelVersion());
      case CONFIGURATION ->
          ImmutableList.of(
              String.format(
                  "%s (build flags or Starlark semantics): %s -> %s",
                  field.label,
                  shorten(baseline.configurationHash()),
                  shorten(query.configurationHash())));
      case EXTERNAL_ENV -> describeEnvParts(baseline.externalEnvParts(), envParts);
      case WORKSPACE_PREFIX ->
          changed(field, "'" + baseline.workspacePrefix() + "'", "'" + query.workspacePrefix() + "'");
      case FAKE_STAMP_DATA ->
          changed(
              field,
              String.valueOf(baseline.useFakeStampData()),
              String.valueOf(query.useFakeStampData()));
      case BASE_STORE ->
          ImmutableList.of(
              field.label
                  + ": the baseline needs base store "
                  + shorten(baseline.requiredBaseStoreId())
                  + ", which is absent or lacks chunk segments");
      case DIRTY_STATE ->
          changed(
              field,
              shorten(baseline.dirtyStateHash()),
              query.dirtyHash() == null ? "clean" : shorten(query.dirtyHash()));
      case COMMIT ->
          changed(field, shorten(baseline.baseCommitSha()), shorten(query.requestedCommit()));
    };
  }

  private static ImmutableList<String> changed(Field field, String before, String after) {
    return ImmutableList.of(field.label + ": " + before + " -> " + after);
  }

  private static ImmutableList<String> describeEnvParts(
      ImmutableSortedMap<String, String> before, ImmutableSortedMap<String, String> after) {
    if (before.isEmpty()) {
      return ImmutableList.of("externalEnv: the baseline does not record the parts");
    }
    TreeSet<String> lines = new TreeSet<>();
    for (String part : changedParts(before, after)) {
      lines.add(describePart(part, before, after));
    }
    return lines.isEmpty()
        ? ImmutableList.of("externalEnv: no recorded part differs")
        : lines.stream().map(line -> "externalEnv: " + line).collect(toImmutableList());
  }

  private static String describePart(
      String part, Map<String, String> before, Map<String, String> after) {
    String change =
        !before.containsKey(part) ? "added" : !after.containsKey(part) ? "removed" : "changed";
    int envName = part.indexOf(ExternalEnvHasher.ENV_PART);
    if (envName >= 0) {
      return part.substring(envName) + " " + change;
    }
    return change.equals("changed")
        ? part + " " + before.get(part) + " -> " + after.get(part)
        : part + " " + change;
  }

  private static TreeSet<String> changedParts(
      ImmutableSortedMap<String, String> before, ImmutableSortedMap<String, String> after) {
    TreeSet<String> changed = new TreeSet<>();
    for (String part : Sets.union(before.keySet(), after.keySet())) {
      if (!before.getOrDefault(part, "").equals(after.getOrDefault(part, ""))) {
        changed.add(part);
      }
    }
    return changed;
  }

  private static String shorten(String hash) {
    return hash.substring(0, Math.min(HASH_CHARS, hash.length()));
  }

  private BaselineMissReport() {}
}
