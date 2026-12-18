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
import static java.util.concurrent.ForkJoinPool.commonPool;

import com.google.common.collect.ImmutableSet;
import com.google.devtools.build.lib.buildtool.util.BuildIntegrationTestCase;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeExecutorOwner;
import com.google.devtools.build.skyframe.InMemoryGraph;
import com.google.devtools.build.skyframe.SkyKey;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Set;
import java.util.zip.CRC32;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.junit.runner.RunWith;
import org.junit.runners.JUnit4;

/** Tests for {@link LocalSkycacheRdepsWriter} SKR1 emission and atomic baseline publishing. */
@RunWith(JUnit4.class)
public final class LocalSkycacheRdepsWriterTest extends BuildIntegrationTestCase {

  @Rule public TemporaryFolder tmpFolder = new TemporaryFolder();

  @Test
  public void buildSkr1Bytes_emitsValidHeaderCrcAndLayersFromSkyframeGraph() throws Exception {
    write(
        "macros/defs.bzl",
        """
        def my_gen(name, srcs, out, tags = []):
            native.genrule(
                name = name,
                srcs = srcs,
                outs = [out],
                cmd = "cat $(SRCS) > $@",
                tags = tags,
            )
        """);
    write("macros/BUILD", "");
    write("pkg/data_a.txt", "hello\n");
    write("pkg/data_b.txt", "world\n");
    write(
        "pkg/BUILD",
        """
        load("//macros:defs.bzl", "my_gen")
        my_gen(
            name = "gen_glob",
            srcs = glob(["*.txt"]),
            out = "gen_glob.out",
        )
        my_gen(
            name = "manual_gen",
            srcs = ["data_a.txt"],
            out = "manual.out",
            tags = ["manual", "mq-barrier"],
        )
        """);
    write(
        "app/BUILD",
        """
        genrule(
            name = "consumer",
            srcs = ["//pkg:gen_glob"],
            outs = ["consumer.out"],
            cmd = "cp $< $@",
        )
        """);

    assertThat(buildTarget("//app:consumer", "//pkg:manual_gen").getSuccess()).isTrue();

    InMemoryGraph graph = getSkyframeExecutor().getEvaluator().getInMemoryGraph();
    ImmutableSet<SkyKey> selected = ImmutableSet.copyOf(graph.getValues().keySet());
    FileOpNodeMemoizingLookup fileOps =
        new FileOpNodeMemoizingLookup(
            new SafeExecutorOwner(commonPool()),
            graph,
            ImmutableSet.of(),
            /* shouldDiscardMemory= */ false,
            /* referencedPackages= */ null);

    byte[] skr1 =
        LocalSkycacheRdepsWriter.buildSkr1Bytes(
            graph,
            selected,
            fileOps,
            "deadbeef1234",
            "flags_abc",
            /* workspaceComplete= */ true);

    assertThat(skr1.length).isGreaterThan(32);
    // Verify magic "TGR1" (collapsed target reverse graph v1)
    assertThat(new String(skr1, 0, 4, UTF_8)).isEqualTo("TGR1");
    ByteBuffer hdr = ByteBuffer.wrap(skr1, 0, 16).order(ByteOrder.LITTLE_ENDIAN);
    hdr.position(4);
    int version = hdr.getInt();
    int featureFlags = hdr.getInt();
    int storedCrc = hdr.getInt();

    assertThat(version).isEqualTo(1);
    assertThat(featureFlags & LocalSkycacheRdepsWriter.FEAT_FILE_DEPS).isNotEqualTo(0);
    assertThat(featureFlags & LocalSkycacheRdepsWriter.FEAT_LISTING_DEPS).isNotEqualTo(0);
    assertThat(featureFlags & LocalSkycacheRdepsWriter.FEAT_TARGET_META).isNotEqualTo(0);
    assertThat(featureFlags & LocalSkycacheRdepsWriter.FEAT_WORKSPACE_COMPLETE).isNotEqualTo(0);

    CRC32 crc = new CRC32();
    crc.update(skr1, 0, 12);
    crc.update(skr1, 16, skr1.length - 16);
    assertThat(storedCrc).isEqualTo((int) crc.getValue());

    assertThat(
            LocalSkycacheRdepsWriter.isWorkspaceCompleteTargetPatterns(
                java.util.List.of("//...", "//rbe:verify_matrix")))
        .isTrue();
    assertThat(
            LocalSkycacheRdepsWriter.isWorkspaceCompleteTargetPatterns(
                java.util.List.of("//...", "-//rbe/verify/...")))
        .isFalse();
    assertThat(
            LocalSkycacheRdepsWriter.isWorkspaceCompleteTargetPatterns(
                java.util.List.of("//app:consumer")))
        .isFalse();

    // Sanity-check key strings appear in the SKR1 string table.
    String asText = new String(skr1, UTF_8);
    assertThat(asText).contains("//pkg:gen_glob");
    assertThat(asText).contains("//app:consumer");
    assertThat(asText).contains("macros/defs.bzl");
    assertThat(asText).contains("mq-barrier");
    assertThat(asText).contains("deadbeef1234");
  }

  @Test
  public void publishBaselineDir_atomicLayoutAndPruneBaselinesExcept() throws Exception {
    Path cacheRoot = tmpFolder.newFolder("skycache").toPath();
    byte[] payload1 = new byte[] {'S', 'K', 'R', '1', 1, 0, 0, 0};
    byte[] payload2 = new byte[] {'S', 'K', 'R', '1', 1, 0, 0, 0, 42};

    Path p1 =
        LocalSkycacheRdepsWriter.publishBaselineDir(
            cacheRoot, "manifest-aaa", "sha111", "flags123", payload1);
    assertThat(Files.isRegularFile(p1)).isTrue();
    assertThat(Files.readAllBytes(p1)).isEqualTo(payload1);
    assertThat(Files.readString(p1.getParent().resolve("manifest.json"), UTF_8))
        .contains("\"baseline_sha\": \"sha111\"");

    Path latest = cacheRoot.resolve("baselines/latest/flags123/rdeps.skr1");
    assertThat(Files.readAllBytes(latest)).isEqualTo(payload1);

    // Publish second baseline and verify latest flips atomically.
    Path p2 =
        LocalSkycacheRdepsWriter.publishBaselineDir(
            cacheRoot, "manifest-bbb", "sha222", "flags123", payload2);
    assertThat(Files.readAllBytes(latest)).isEqualTo(payload2);
    assertThat(Files.isRegularFile(p2)).isTrue();

    // Prune everything except manifest-bbb.
    int pruned = LocalSkycacheRdepsWriter.pruneBaselinesExcept(cacheRoot, Set.of("manifest-bbb"));
    assertThat(pruned).isEqualTo(1);
    assertThat(Files.exists(cacheRoot.resolve("baselines/manifest-aaa"))).isFalse();
    assertThat(Files.exists(cacheRoot.resolve("baselines/manifest-bbb/rdeps.skr1"))).isTrue();
    assertThat(Files.readAllBytes(latest)).isEqualTo(payload2);
  }

  @Test
  public void writeAtomicFile_createsParentsAndReplacesAtomically() throws Exception {
    Path root = tmpFolder.newFolder("rdeps-stage").toPath();
    Path target = root.resolve("baselines/cand123/rdeps.skr1");
    byte[] payload1 = new byte[] {'S', 'K', 'R', '1', 1, 0, 0, 0};
    byte[] payload2 = new byte[] {'S', 'K', 'R', '1', 1, 0, 0, 0, 99};

    LocalSkycacheRdepsWriter.writeAtomicFile(target, payload1);
    assertThat(Files.readAllBytes(target)).isEqualTo(payload1);
    assertThat(Files.exists(root.resolve("baselines/latest"))).isFalse();

    LocalSkycacheRdepsWriter.writeAtomicFile(target, payload2);
    assertThat(Files.readAllBytes(target)).isEqualTo(payload2);
  }
}
