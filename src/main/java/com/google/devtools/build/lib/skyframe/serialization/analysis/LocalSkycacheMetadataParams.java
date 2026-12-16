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

import com.google.common.collect.ImmutableList;
import com.google.devtools.build.lib.skyframe.serialization.SkycacheMetadataParams;
import java.util.Collection;
import java.util.Map;
import java.util.Set;

/** Concrete {@link SkycacheMetadataParams} implementation for OSS Local Skycache. */
final class LocalSkycacheMetadataParams implements SkycacheMetadataParams {

  private long evaluatingVersion;
  private String bazelVersion = "";
  private String configurationHash = "";
  private boolean useFakeStampData;
  private Collection<String> targets = ImmutableList.of();
  private Collection<String> configFlags = ImmutableList.of();

  @Override
  public void init(
      long clNumber,
      String bazelVersion,
      Collection<String> targets,
      boolean useFakeStampData,
      Map<String, String> userOptions,
      Set<String> projectSclOptions) {
    this.evaluatingVersion = clNumber;
    this.bazelVersion = bazelVersion;
    this.targets = ImmutableList.copyOf(targets);
    this.useFakeStampData = useFakeStampData;
    ImmutableList.Builder<String> flagsBuilder = ImmutableList.builder();
    for (Map.Entry<String, String> entry : userOptions.entrySet()) {
      flagsBuilder.add(
          entry.getValue().isEmpty()
              ? "--" + entry.getKey()
              : "--" + entry.getKey() + "=" + entry.getValue());
    }
    this.configFlags = flagsBuilder.build();
  }

  @Override
  public void setOriginalConfigurationOptions(Set<String> configOptions) {
    // User options already captured in init().
  }

  @Override
  public void setConfigurationHash(String configurationHash) {
    this.configurationHash = configurationHash;
  }

  @Override
  public long getEvaluatingVersion() {
    return evaluatingVersion;
  }

  @Override
  public String getConfigurationHash() {
    return configurationHash;
  }

  @Override
  public String getBazelVersion() {
    return bazelVersion;
  }

  @Override
  public boolean getUseFakeStampData() {
    return useFakeStampData;
  }

  @Override
  public Collection<String> getTargets() {
    return targets;
  }

  @Override
  public Collection<String> getConfigFlags() {
    return configFlags;
  }
}
