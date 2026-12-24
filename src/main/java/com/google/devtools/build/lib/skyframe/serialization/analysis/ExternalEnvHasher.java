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

import com.google.common.collect.ImmutableSortedMap;
import com.google.common.hash.Hasher;
import com.google.common.hash.Hashing;
import java.util.TreeMap;
import javax.annotation.Nullable;

/**
 * Hashes the external environment, and keeps a short digest of each named part so that a baseline
 * miss can name the part that changed.
 *
 * <p>The parts do not affect the hash.
 */
final class ExternalEnvHasher {
  static final String ENV_PART = "env:";

  private static final int PART_DIGEST_CHARS = 8;

  /**
   * An environment value can be a secret, and the digest goes to a file. 16 bits show that a value
   * changed, but cannot confirm a guess of the value.
   */
  private static final int ENV_PART_DIGEST_CHARS = 4;

  /** The hash of the external environment, and a short digest of each part by name. */
  record ExternalEnv(String hash, ImmutableSortedMap<String, String> parts) {}

  private final Hasher whole = Hashing.sha256().newHasher();
  private final TreeMap<String, String> parts = new TreeMap<>();
  @Nullable private String partName;
  @Nullable private Hasher part;

  /** Ends the current part. All input up to the next call belongs to {@code name}. */
  void startPart(String name) {
    endPart();
    partName = name;
    part = Hashing.sha256().newHasher();
    byte[] nameBytes = name.getBytes(UTF_8);
    part.putInt(nameBytes.length).putBytes(nameBytes);
  }

  void endPart() {
    if (part == null) {
      return;
    }
    int chars = partName.contains(ENV_PART) ? ENV_PART_DIGEST_CHARS : PART_DIGEST_CHARS;
    parts.put(partName, part.hash().toString().substring(0, chars));
    partName = null;
    part = null;
  }

  void putLengthPrefixed(String s) {
    byte[] bytes = s.getBytes(UTF_8);
    putInt(bytes.length);
    putBytes(bytes);
  }

  void putInt(int i) {
    whole.putInt(i);
    if (part != null) {
      part.putInt(i);
    }
  }

  void putBytes(byte[] bytes) {
    whole.putBytes(bytes);
    if (part != null) {
      part.putBytes(bytes);
    }
  }

  ExternalEnv finish() {
    endPart();
    return new ExternalEnv(whole.hash().toString(), ImmutableSortedMap.copyOf(parts));
  }
}
