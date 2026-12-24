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

import com.google.common.collect.ImmutableSet;
import com.google.devtools.build.lib.skyframe.serialization.analysis.LocalSkycacheMetadataStore.BaselineRecord;
import java.util.EnumSet;
import javax.annotation.Nullable;

/** What an invocation requires of a baseline. A baseline is compatible if no {@link Field} differs. */
record BaselineQuery(
    String bazelVersion,
    String configurationHash,
    String externalEnvHash,
    String workspacePrefix,
    boolean useFakeStampData,
    String headCommit,
    String requestedCommit,
    @Nullable String dirtyHash,
    String baseStoreId,
    ImmutableSet<String> baseChunkSegments) {

  /** A property of a baseline that can make it incompatible with an invocation. */
  enum Field {
    BAZEL_VERSION("bazelVersion"),
    CONFIGURATION("configuration"),
    EXTERNAL_ENV("externalEnv"),
    WORKSPACE_PREFIX("workspacePrefix"),
    FAKE_STAMP_DATA("useFakeStampData"),
    BASE_STORE("baseStore"),
    DIRTY_STATE("dirtyState"),
    COMMIT("commit");

    final String label;

    Field(String label) {
      this.label = label;
    }
  }

  EnumSet<Field> mismatches(BaselineRecord baseline) {
    EnumSet<Field> mismatches = EnumSet.noneOf(Field.class);
    for (Field field : Field.values()) {
      if (!matches(field, baseline)) {
        mismatches.add(field);
      }
    }
    return mismatches;
  }

  private boolean matches(Field field, BaselineRecord baseline) {
    return switch (field) {
      case BAZEL_VERSION -> baseline.bazelVersion().equals(bazelVersion);
      case CONFIGURATION -> baseline.configurationHash().equals(configurationHash);
      case EXTERNAL_ENV -> baseline.externalEnvHash().equals(externalEnvHash);
      case WORKSPACE_PREFIX -> baseline.workspacePrefix().equals(workspacePrefix);
      case FAKE_STAMP_DATA -> baseline.useFakeStampData() == useFakeStampData;
      case BASE_STORE ->
          baseline.requiredBaseStoreId().isEmpty()
              || (baseline.requiredBaseStoreId().equals(baseStoreId)
                  && baseChunkSegments.containsAll(baseline.requiredBaseChunkSegments()));
      // A dirty baseline is only valid for the exact same dirty state.
      case DIRTY_STATE -> baseline.clean() || baseline.dirtyStateHash().equals(dirtyHash);
      case COMMIT -> requestedCommit.isEmpty() || baseline.baseCommitSha().equals(requestedCommit);
    };
  }
}
