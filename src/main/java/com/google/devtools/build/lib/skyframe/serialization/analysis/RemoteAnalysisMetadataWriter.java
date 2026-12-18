// Copyright 2025 The Bazel Authors. All rights reserved.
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

import java.io.IOException;
import java.util.Collection;

/** Handle to a service that consumes metadata about uploaded analysis values. */
public interface RemoteAnalysisMetadataWriter {
  /** Adds the cached targets into the metadata table */
  boolean addTopLevelTargets(
      String invocationId,
      long evaluatingVersion,
      String configurationHash,
      boolean useFakeStampData,
      String blazeVersion,
      Collection<String> targets,
      Collection<String> configFlags)
      throws IOException, InterruptedException;

  /**
   * Returns true if a failed or rejected metadata/segment publication should fail the Bazel
   * command rather than only logging a warning.
   */
  default boolean failBuildOnWriteFailure() {
    return false;
  }

  /** Returns true if this writer should also receive an in-memory SKR1 reverse index on upload. */
  default boolean wantsReverseIndex() {
    return false;
  }

  /** Baseline git commit SHA embedded into the SKR1 header. */
  default String getReverseIndexBaselineSha() {
    return "";
  }

  /** Configuration/flags hash embedded into the SKR1 header. */
  default String getReverseIndexFlagsHash() {
    return "";
  }

  /** Stages the encoded SKR1 reverse-index bytes for atomic publication alongside the manifest. */
  default void stageReverseIndex(byte[] skr1Bytes) {}

  /**
   * Optional direct output path for rdeps-only SKR1 staging. When non-empty, frontier upload writes
   * SKR1 atomically to this path and skips SKY5 chunk serialization and manifest publication.
   */
  default String getReverseIndexOutputPath() {
    return "";
  }

  /**
   * Returns true iff the uploading invocation covered the full main-repo workspace universe
   * ({@code //...} without negative exclusions), allowing {@code FEAT_WORKSPACE_COMPLETE}.
   */
  default boolean isReverseIndexWorkspaceComplete() {
    return false;
  }
}
