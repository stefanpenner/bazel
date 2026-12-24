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

import com.google.common.collect.Maps;
import com.google.common.hash.Hashing;
import com.google.devtools.build.lib.skyframe.serialization.analysis.ExternalEnvHasher.ExternalEnv;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.JUnit4;

@RunWith(JUnit4.class)
public final class ExternalEnvHasherTest {

  /** Baselines from before the parts existed must stay compatible. */
  @Test
  public void parts_doNotAffectTheHash() {
    byte[] content = {1, 2, 3};
    String expected =
        Hashing.sha256()
            .newHasher()
            .putInt(9)
            .putBytes("format:v2".getBytes(UTF_8))
            .putInt(1)
            .putBytes("v".getBytes(UTF_8))
            .putInt(3)
            .putBytes(content)
            .hash()
            .toString();

    ExternalEnvHasher hasher = new ExternalEnvHasher();
    hasher.putLengthPrefixed("format:v2");
    hasher.startPart("env:A");
    hasher.putLengthPrefixed("v");
    hasher.startPart("file:B");
    hasher.putInt(content.length);
    hasher.putBytes(content);

    assertThat(hasher.finish().hash()).isEqualTo(expected);
  }

  @Test
  public void changedInput_changesOnlyItsPart() {
    ExternalEnv before = hash("env-1", "file-1");

    assertThat(Maps.difference(before.parts(), hash("env-2", "file-1").parts()).entriesDiffering())
        .containsKey("env:A");
    assertThat(Maps.difference(before.parts(), hash("env-1", "file-2").parts()).entriesDiffering())
        .containsKey("file:B");
    assertThat(Maps.difference(before.parts(), hash("env-2", "file-1").parts()).entriesInCommon())
        .containsKey("file:B");
    assertThat(Maps.difference(before.parts(), hash("env-1", "file-2").parts()).entriesInCommon())
        .containsKey("env:A");
  }

  @Test
  public void envPart_keepsOnly16Bits() {
    ExternalEnv env = hash("env-1", "file-1");

    assertThat(env.parts().get("env:A")).hasLength(4);
    assertThat(env.parts().get("file:B")).hasLength(8);
  }

  private static ExternalEnv hash(String envValue, String fileContent) {
    ExternalEnvHasher hasher = new ExternalEnvHasher();
    hasher.startPart("env:A");
    hasher.putLengthPrefixed(envValue);
    hasher.startPart("file:B");
    hasher.putLengthPrefixed(fileContent);
    return hasher.finish();
  }
}
