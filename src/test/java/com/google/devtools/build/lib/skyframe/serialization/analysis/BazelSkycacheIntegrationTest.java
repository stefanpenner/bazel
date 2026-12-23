// Copyright 2024 The Bazel Authors. All rights reserved.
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
import static com.google.common.collect.Iterables.getOnlyElement;
import static com.google.common.truth.Truth.assertThat;
import static com.google.common.truth.Truth.assertWithMessage;
import static com.google.common.util.concurrent.Futures.immediateFuture;
import static java.nio.charset.StandardCharsets.UTF_8;
import static java.util.concurrent.ForkJoinPool.commonPool;
import static org.junit.Assert.assertThrows;
import static org.mockito.Mockito.mock;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.google.common.util.concurrent.ListenableFuture;
import com.google.devtools.build.lib.actions.ActionLookupData;
import com.google.devtools.build.lib.actions.Artifact.TreeArtifact;
import com.google.devtools.build.lib.analysis.BlazeDirectories;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeExecutor;
import com.google.devtools.build.lib.concurrent.safeexecutor.SafeExecutorOwner;
import com.google.devtools.build.lib.runtime.BlazeRuntime;
import com.google.devtools.build.lib.runtime.CommandEnvironment;
import com.google.devtools.build.lib.runtime.WorkspaceBuilder;
import com.google.devtools.build.lib.server.GcAndInternerShrinkingIdleTask;
import com.google.devtools.build.lib.server.IdleTask;
import com.google.devtools.build.lib.skyframe.ConfiguredTargetKey;
import com.google.devtools.build.lib.skyframe.SkyFunctions;
import com.google.devtools.build.lib.skyframe.WorkspaceStatusValue;
import com.google.devtools.build.lib.skyframe.serialization.FingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.InMemoryFingerprintValueStore;
import com.google.devtools.build.lib.skyframe.serialization.KeyBytesProvider;
import com.google.devtools.build.lib.skyframe.serialization.SerializationModule;
import com.google.devtools.build.lib.skyframe.serialization.WriteStatus;
import com.google.devtools.build.lib.skyframe.serialization.WriteStatuses;
import com.google.devtools.build.lib.util.AbruptExitException;
import com.google.devtools.build.lib.testutil.TestConstants;
import com.google.devtools.build.lib.versioning.LongVersionGetter;
import com.google.devtools.build.skyframe.SkyKey;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicReference;
import javax.annotation.Nullable;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.JUnit4;

@RunWith(JUnit4.class)
public final class BazelSkycacheIntegrationTest extends SkycacheIntegrationTestBase {
  private final LongVersionGetter versionGetter = mock(LongVersionGetter.class);
  private final FailingFingerprintValueStore failingStore = new FailingFingerprintValueStore();

  /** Set by the tests that use a real on-disk store in place of {@link #failingStore}. */
  @Nullable private LocalSkycacheServicesSupplier localSkycache;

  private static class FailingFingerprintValueStore implements FingerprintValueStore {
    private final FingerprintValueStore delegate = new InMemoryFingerprintValueStore();
    private final AtomicBoolean shouldFail = new AtomicBoolean();
    private final AtomicInteger failCounter = new AtomicInteger();
    private final AtomicReference<KeyBytesProvider> lastFailedKey = new AtomicReference<>();

    private void failNextPut() {
      shouldFail.set(true);
    }

    private int getFailCounter() {
      return failCounter.get();
    }

    private KeyBytesProvider getFailedKey() {
      return lastFailedKey.get();
    }

    @Override
    public WriteStatus put(KeyBytesProvider fingerprint, byte[] serializedBytes) {
      if (shouldFail.getAndSet(false)) {
        failCounter.getAndIncrement();
        lastFailedKey.set(fingerprint);
        return WriteStatuses.immediateFailedWriteStatus(
            new IOException("Simulated write failure for " + fingerprint));
      }
      return delegate.put(fingerprint, serializedBytes);
    }

    @Override
    public ListenableFuture<byte[]> get(KeyBytesProvider fingerprint) throws IOException {
      return delegate.get(fingerprint);
    }
  }

  private class ModuleWithOverrides extends SerializationModule {
    @Override
    public void workspaceInit(
        BlazeRuntime runtime, BlazeDirectories directories, WorkspaceBuilder builder) {
      super.workspaceInit(runtime, directories, builder);
      builder.allowExternalRepositories(true);
    }

    @Override
    public void commandStart(CommandEnvironment env) {
      if (localSkycache == null) {
        env.setVersionGetter(versionGetter);
      }
    }

    @Override
    protected RemoteAnalysisCachingServicesSupplier getAnalysisCachingServicesSupplier(
        BlazeRuntime runtime) {
      return localSkycache != null ? localSkycache : new TestServicesSupplier(failingStore);
    }
  }

  private static class TestServicesSupplier implements RemoteAnalysisCachingServicesSupplier {
    private final ListenableFuture<FingerprintValueStore> fingerprintValueStore;

    /** This is safe and does not leak because the underlying commonPool is never shut down. */
    private final SafeExecutorOwner commandExecutor = new SafeExecutorOwner(commonPool());

    private TestServicesSupplier(FailingFingerprintValueStore failingStore) {
      this.fingerprintValueStore = immediateFuture(failingStore);
    }

    @Override
    public ListenableFuture<FingerprintValueStore> getFingerprintValueStore() {
      return fingerprintValueStore;
    }

    @Override
    public SafeExecutor getCommandExecutor() {
      return commandExecutor;
    }

    @Override
    public void resetCommandState() {}
  }

  @Override
  protected BlazeRuntime.Builder getRuntimeBuilder() throws Exception {
    return super.getRuntimeBuilder().addBlazeModule(new ModuleWithOverrides());
  }

  @Test
  public void buildCommand_uploadsFrontierBytesWithUploadMode() throws Exception {
    setupScenarioWithAspects();
    assertUploadSuccess("//bar:one");

    var listener = getSkycacheListener();
    assertThat(listener.getSerializedKeysCount()).isAtLeast(9); // for Bazel
    assertThat(listener.getSkyfunctionCounts().count(SkyFunctions.CONFIGURED_TARGET))
        .isAtLeast(9); // for Bazel
  }

  @Test
  public void buildCommand_withWriteFailure_reportsErrorAndCompletes() throws Exception {
    setupScenarioWithAspects();

    failingStore.failNextPut();

    addOptions(UPLOAD_MODE_OPTION);
    var thrown = assertThrows(AbruptExitException.class, () -> buildTarget("//bar:one"));
    assertThat(thrown)
        .hasMessageThat()
        .contains("Simulated write failure for " + failingStore.getFailedKey());

    assertThat(failingStore.getFailCounter()).isEqualTo(1);
    assertContainsEvent("Simulated write failure for " + failingStore.getFailedKey());
  }

  @Test
  public void treeArtifactCoverage() throws Exception {
    write(
        "tree/rule.bzl",
        """
        def _tree_rule_impl(ctx):
            dir = ctx.actions.declare_directory(ctx.attr.name + "_dir")
            ctx.actions.run_shell(
                outputs = [dir],
                command = "mkdir -p " + dir.path + " && touch " + dir.path + "/file.txt",
            )
            return [DefaultInfo(files = depset([dir]))]
        tree_rule = rule(
            implementation = _tree_rule_impl,
        )
        """);
    write(
        "tree/BUILD",
        """
        load("//tree:rule.bzl", "tree_rule")
        tree_rule(name = "my_tree")
        """);

    assertUploadSuccess("//tree:my_tree");

    var serializedKeys = getSkycacheListener().getSerializedKeys();

    // Verify that tree artifacts (which are DerivedArtifacts that do not have generating action
    // keys)
    // are serialized as TreeArtifact keys in the frontier.
    var treeArtifacts = filterKeys(serializedKeys, TreeArtifact.class);
    assertThat(treeArtifacts).isNotEmpty();
    assertThat(
            treeArtifacts.stream()
                .map(TreeArtifact::getRootRelativePathString)
                .collect(toImmutableList()))
        .containsExactly("tree/my_tree_dir");
  }

  @Test
  public void constantMetadataCoverage() throws Exception {
    write("bar/BUILD", "genrule(name = 'one', outs = ['one.txt'], cmd = 'touch $@')");
    var unused = getSkyframeExecutor().getWorkspaceStatusArtifacts(events.reporter());
    assertUploadSuccess("//bar:one");

    var serializedKeys = getSkycacheListener().getSerializedKeys();

    // Verify that unshareable artifacts/actions (such as constant metadata artifacts or status
    // actions) are NOT serialized, but they DO exist in the graph (proving we actually filtered
    // them).
    assertThat(
            filterKeys(serializedKeys, ActionLookupData.class).stream()
                .filter(data -> !data.valueIsShareable())
                .collect(toImmutableList()))
        .isEmpty();
    assertThat(
            filterKeys(
                    getSkyframeExecutor().getEvaluator().getInMemoryGraph().getValues().keySet(),
                    ActionLookupData.class)
                .stream()
                .filter(data -> !data.valueIsShareable())
                .collect(toImmutableList()))
        .containsExactly(ActionLookupData.create(WorkspaceStatusValue.BUILD_INFO_KEY, 0));
  }

  /** The size of the {@code //app:one} value after compression is more than this. */
  private static final long MIN_PAYLOAD_BYTES = 50_000;

  /**
   * Gets {@code @bazel_tools} from the install base when the on-disk store is in use, because that
   * store refuses a build with a repository override.
   */
  @Override
  protected void setupOptions() throws Exception {
    super.setupOptions();
    if (localSkycache == null) {
      return;
    }
    getRuntimeWrapper().resetOptions();
    addOptions("--default_visibility=public", "--noshow_progress", "--nouse_ijars");
    getRuntimeWrapper().addOptions(TestConstants.PRODUCT_SPECIFIC_FLAGS);
    getRuntimeWrapper().addOptions(TestConstants.PRODUCT_SPECIFIC_BUILD_LANG_OPTIONS);
    var embeddedTools = directories.getEmbeddedBinariesRoot().getRelative("embedded_tools");
    if (!embeddedTools.exists()) {
      embeddedTools.createSymbolicLink(getWorkspace().getRelative("embedded_tools"));
    }
  }

  /** Replaces the in-memory store with an empty on-disk store. */
  private void useLocalSkycache() throws Exception {
    localSkycache = new LocalSkycacheServicesSupplier();
    createRuntimeWrapper();
    addOptions("--experimental_local_skycache_dir=" + getWorkspace().getParentDirectory() + "/sky");
  }

  /** Primes an on-disk store with {@code //app:one}, whose value is large. */
  private void primeLocalSkycache() throws Exception {
    useLocalSkycache();
    write(
        "app/rule.bzl",
        """
        TextInfo = provider(fields = ["text"])
        def _text_impl(ctx):
            return [TextInfo(text = ctx.attr.text)]
        text = rule(implementation = _text_impl, attrs = {"text": attr.string()})
        def noise():
            # Digits that do not compress well.
            return "".join([str(hash("a%d" % i) * hash("b%d" % i)) for i in range(10000)])
        def _app_impl(ctx):
            out = ctx.actions.declare_file(ctx.label.name + ".txt")
            ctx.actions.write(out, ctx.attr.platform[TextInfo].text)
            return [DefaultInfo(files = depset([out]))]
        app = rule(implementation = _app_impl, attrs = {"platform": attr.label()})
        """);
    // The deprecation text is in the entry of the target. Provider values have their own entries,
    // which a lookup of an invalidated target never reads.
    write(
        "app/BUILD",
        "load(':rule.bzl', 'app', 'noise')",
        "app(name = 'one', platform = '//platform:p', deprecation = noise())");
    writePlatform("v1");
    commitWorkspace();
    assertUploadSuccess("//app:one");
  }

  private void commitWorkspace() throws Exception {
    git("init", "-q");
    // A background Git process would write to the workspace while the test deletes it.
    git("config", "maintenance.auto", "false");
    git("config", "gc.auto", "0");
    git("config", "core.fsmonitor", "false");
    git("add", "-A");
    git("-c", "user.name=Test", "-c", "user.email=test@example.com", "commit", "-q", "-m", "init");
  }

  private void writePlatform(String text) throws Exception {
    write(
        "platform/BUILD",
        "load('//app:rule.bzl', 'text')",
        "text(name = 'p', text = '" + text + "')");
  }

  private void git(String... args) throws Exception {
    var command = ImmutableList.<String>builder().add("git").add(args).build();
    Process process =
        new ProcessBuilder(command)
            .directory(Path.of(getWorkspace().getPathString()).toFile())
            .redirectErrorStream(true)
            .start();
    String output = new String(process.getInputStream().readAllBytes(), UTF_8);
    assertWithMessage(output).that(process.waitFor()).isEqualTo(0);
  }

  private String buildAppCold(String modeOption) throws Exception {
    getSkyframeExecutor().resetEvaluator();
    addOptions(modeOption);
    buildTarget("//app:one");
    return readContentAsLatin1String(getOnlyElement(getArtifacts("//app:one")));
  }

  private FingerprintValueStore.Stats storeStats() {
    return localSkycache.getDiskStoreForTesting().getStats();
  }

  private ImmutableSet<String> hitConfiguredTargets() {
    return getLabelStrings(
        ImmutableSet.copyOf(
            filterKeys(getSkycacheListener().getCacheHits(), ConfiguredTargetKey.class)));
  }

  private ImmutableList<IdleTask> idleTasks() {
    return getRuntimeWrapper().getLastCommandResult().getIdleTasks();
  }

  private void runTrimTask() throws Exception {
    for (IdleTask task : idleTasks()) {
      if (task.displayName().equals("Skycache trim")) {
        task.run();
      }
    }
  }

  @Test
  public void invalidatedPlatform_doesNotCopyPayloads() throws Exception {
    primeLocalSkycache();

    assertThat(buildAppCold(DOWNLOAD_MODE_OPTION)).isEqualTo("v1");
    assertThat(hitConfiguredTargets()).contains("//app:one");
    assertThat(storeStats().valueBytesReceived()).isGreaterThan(MIN_PAYLOAD_BYTES);

    writePlatform("v2");
    String output = buildAppCold(DOWNLOAD_MODE_OPTION);
    assertThat(hitConfiguredTargets()).containsNoneOf("//app:one", "//platform:p");
    assertThat(storeStats().entriesFound()).isGreaterThan(0);
    assertThat(storeStats().valueBytesReceived()).isLessThan(MIN_PAYLOAD_BYTES / 5);

    assertThat(output).isEqualTo("v2");
    assertThat(buildAppCold(OFF_MODE_OPTION)).isEqualTo(output);
  }

  @Test
  public void idleTrim_unmapsStoreAndNextDownloadIsIdentical() throws Exception {
    primeLocalSkycache();
    String output = buildAppCold(DOWNLOAD_MODE_OPTION);
    ImmutableSet<SkyKey> hits = ImmutableSet.copyOf(getSkycacheListener().getCacheHits());
    long requests = storeStats().entriesFound() + storeStats().entriesNotFound();
    assertThat(hits).isNotEmpty();
    assertThat(localSkycache.openSegmentHandleCountForTesting()).isGreaterThan(0);

    runTrimTask();
    assertThat(localSkycache.openSegmentHandleCountForTesting()).isEqualTo(0);
    // The graph in memory does not need the store.
    buildTarget("//app:one");
    assertThat(readContentAsLatin1String(getOnlyElement(getArtifacts("//app:one"))))
        .isEqualTo(output);

    runTrimTask();
    assertThat(buildAppCold(DOWNLOAD_MODE_OPTION)).isEqualTo(output);
    assertThat(getSkycacheListener().getCacheHits()).containsExactlyElementsIn(hits);
    assertThat(storeStats().entriesFound() + storeStats().entriesNotFound()).isEqualTo(requests);
    assertThat(localSkycache.openSegmentHandleCountForTesting()).isGreaterThan(0);
  }

  @Test
  public void idleTrim_runsBeforeIdleGc() throws Exception {
    primeLocalSkycache();

    ImmutableList<IdleTask> tasks = idleTasks();
    IdleTask gc =
        getOnlyElement(
            tasks.stream().filter(GcAndInternerShrinkingIdleTask.class::isInstance).toList());
    IdleTask trim =
        getOnlyElement(
            tasks.stream().filter(t -> t.displayName().equals("Skycache trim")).toList());
    // Tasks with the same delay run in the order of registration.
    assertThat(trim.delay()).isEqualTo(gc.delay());
    assertThat(tasks.indexOf(trim)).isLessThan(tasks.indexOf(gc));
  }

  @Test
  public void noCompatibleBaseline_unmapsStore() throws Exception {
    primeLocalSkycache();
    assertThat(localSkycache.openSegmentHandleCountForTesting()).isGreaterThan(0);

    addOptions("--compilation_mode=opt");
    assertThat(buildAppCold(DOWNLOAD_MODE_OPTION)).isEqualTo("v1");
    assertContainsEvent("no compatible primed baseline found");
    assertThat(localSkycache.openSegmentHandleCountForTesting()).isEqualTo(0);

    addOptions("--compilation_mode=fastbuild");
    assertThat(buildAppCold(DOWNLOAD_MODE_OPTION)).isEqualTo("v1");
    assertThat(hitConfiguredTargets()).contains("//app:one");
  }

  /** Primes the store with a package that globs over a subpackage, and with a user of a .bzl file. */
  private void primePackageBoundaries() throws Exception {
    useLocalSkycache();
    write("a/BUILD", "filegroup(name = 'x', srcs = glob(['**']))");
    write("a/f.txt", "f");
    write("a/new/g.txt", "g");
    write("a/sub/BUILD", "filegroup(name = 's')");
    write("a/sub/h.txt", "h");
    write("defs/BUILD", "filegroup(name = 'd')");
    write(
        "defs/x.bzl",
        """
        def x(name):
            native.filegroup(name = name)
        """);
    write("b/BUILD", "load('//defs:x.bzl', 'x')", "x(name = 'y')");
    commitWorkspace();
    assertUploadSuccess("//a:x", "//b:y");

    assertThat(hitsAfterColdBuild("//a:x", "//b:y")).containsAtLeast("//a:x", "//b:y");
  }

  /**
   * Builds {@code targets} with an empty graph and the store, and returns the configured targets
   * that the store supplied.
   */
  private ImmutableSet<String> hitsAfterColdBuild(String... targets) throws Exception {
    getSkyframeExecutor().resetEvaluator();
    addOptions(DOWNLOAD_MODE_OPTION);
    buildTarget(targets);
    return hitConfiguredTargets();
  }

  private void append(String path, String line) throws Exception {
    Files.writeString(workspacePath(path), line + "\n", StandardOpenOption.APPEND);
  }

  private Path workspacePath(String path) {
    return Path.of(getWorkspace().getRelative(path).getPathString());
  }

  @Test
  public void subpackageBuildFileContentEdit_keepsHitOfGlobbingPackage() throws Exception {
    primePackageBoundaries();
    append("a/sub/BUILD", "# comment");
    assertThat(hitsAfterColdBuild("//a:x")).contains("//a:x");
  }

  @Test
  public void bzlPackageBuildFileContentEdit_keepsHitOfLoadingPackage() throws Exception {
    primePackageBoundaries();
    append("defs/BUILD", "# comment");
    assertThat(hitsAfterColdBuild("//b:y")).contains("//b:y");
  }

  @Test
  public void buildFileContentEdit_missesItsOwnPackage() throws Exception {
    primePackageBoundaries();
    append("a/BUILD", "# comment");
    assertThat(hitsAfterColdBuild("//a:x")).doesNotContain("//a:x");
  }

  @Test
  public void subpackageBuildFileDeleted_missesGlobbingPackage() throws Exception {
    primePackageBoundaries();
    Files.delete(workspacePath("a/sub/BUILD"));
    assertThat(hitsAfterColdBuild("//a:x")).doesNotContain("//a:x");
  }

  @Test
  public void subpackageBuildFileAdded_missesGlobbingPackage() throws Exception {
    primePackageBoundaries();
    write("a/new/BUILD", "");
    assertThat(hitsAfterColdBuild("//a:x")).doesNotContain("//a:x");
  }

  @Test
  public void subpackageBuildFileReplacedWithSymlink_missesGlobbingPackage() throws Exception {
    primePackageBoundaries();
    Files.delete(workspacePath("a/sub/BUILD"));
    Files.createSymbolicLink(workspacePath("a/sub/BUILD"), Path.of("h.txt"));
    assertThat(hitsAfterColdBuild("//a:x")).doesNotContain("//a:x");
  }

  @Test
  public void subpackageBuildFileReplacedWithDirectory_missesGlobbingPackage() throws Exception {
    primePackageBoundaries();
    Files.delete(workspacePath("a/sub/BUILD"));
    Files.createDirectory(workspacePath("a/sub/BUILD"));
    assertThat(hitsAfterColdBuild("//a:x")).doesNotContain("//a:x");
  }

  /**
   * Compares cached builds of random package trees with uncached builds after random edits.
   *
   * <p>A content edit to a BUILD file must invalidate exactly the targets that load its package.
   * No edit may change the output of a cached build relative to an uncached one.
   */
  @Test
  public void randomPackageTrees_cachedBuildMatchesUncachedBuild() throws Exception {
    var random = new Random(20261223);
    useLocalSkycache();
    write(
        "rules/rule.bzl",
        """
        TextInfo = provider(fields = ["text"])
        def _node_impl(ctx):
            text = "|".join(
                [ctx.attr.text] +
                sorted([f.short_path for f in ctx.files.srcs]) +
                ["(" + d[TextInfo].text + ")" for d in ctx.attr.deps],
            )
            out = ctx.actions.declare_file(ctx.label.name + ".out")
            ctx.actions.write(out, text)
            return [TextInfo(text = text), DefaultInfo(files = depset([out]))]
        node = rule(implementation = _node_impl, attrs = {
            "text": attr.string(),
            "srcs": attr.label_list(allow_files = True),
            "deps": attr.label_list(),
        })
        """);
    write("rules/BUILD", "");

    int size = 6;
    var packages = new ArrayList<String>();
    // users.get(i) holds every package whose target needs package i, including i.
    var users = new ArrayList<Set<Integer>>();
    for (int i = 0; i < size; i++) {
      packages.add(
          i == 0 || random.nextInt(4) == 0
              ? "p" + i
              : packages.get(random.nextInt(i)) + (random.nextBoolean() ? "/mid" : "") + "/p" + i);
      users.add(new HashSet<>(Set.of(i)));
      String deps = "";
      if (i > 0 && random.nextBoolean()) {
        int dep = random.nextInt(i);
        deps = "'//" + packages.get(dep) + ":t'";
        for (Set<Integer> usersOfPackage : users) {
          if (usersOfPackage.contains(dep)) {
            usersOfPackage.add(i);
          }
        }
      }
      write(packages.get(i) + "/v.bzl", "V = 'v" + i + "'");
      write(packages.get(i) + "/data/f.txt", "f");
      write(
          packages.get(i) + "/BUILD",
          "load('//rules:rule.bzl', 'node')",
          "load('//" + packages.get(random.nextInt(i + 1)) + ":v.bzl', 'V')",
          "node(name = 't', text = V, srcs = glob(['**']), deps = [" + deps + "])");
    }
    commitWorkspace();
    var all = packages.stream().map(p -> "//" + p + ":t").toArray(String[]::new);
    assertUploadSuccess(all);

    for (int i = 0; i < size; i++) {
      String edited = packages.get(i);
      append(edited + "/BUILD", "node(name = 'extra" + i + "')");
      var expectedMisses = new HashSet<String>();
      for (int user : users.get(i)) {
        expectedMisses.add(all[user]);
      }

      ImmutableSet<String> hits = hitsAfterColdBuild(all);
      var misses = new HashSet<>(ImmutableSet.copyOf(all));
      misses.removeAll(hits);
      assertWithMessage("misses after an edit to %s/BUILD", edited)
          .that(misses)
          .containsExactlyElementsIn(expectedMisses);
      assertCachedOutputsMatchUncached(all);
      restoreCommittedOutputs(all);
    }

    for (int i = 0; i < size; i++) {
      // A new package takes files from the glob of the enclosing package.
      write(packages.get(i) + "/data/BUILD", "");
      var unused = hitsAfterColdBuild(all);
      assertCachedOutputsMatchUncached(all);
      Files.delete(workspacePath(packages.get(i) + "/data/BUILD"));
      restoreCommittedOutputs(all);
    }

    for (int i = 0; i < size; i++) {
      // A deleted package gives its files to the glob of the enclosing package.
      String deleted = packages.get(i);
      Files.delete(workspacePath(deleted + "/BUILD"));
      String[] remaining = remainingTargets(all, users.get(i), deleted);
      if (remaining.length > 0) {
        var unused = hitsAfterColdBuild(remaining);
        assertCachedOutputsMatchUncached(remaining);
      }
      restoreCommittedOutputs(all);
    }
  }

  /**
   * Reverts the edits, and writes the outputs of the committed workspace to disk.
   *
   * <p>A cached action does not replace an output that an earlier build left on disk. So a stale
   * output there would look like a stale cache entry.
   */
  private void restoreCommittedOutputs(String... targets) throws Exception {
    git("checkout", "-q", "--", ".");
    getSkyframeExecutor().resetEvaluator();
    addOptions(OFF_MODE_OPTION);
    buildTarget(targets);
  }

  /** The targets that still build after the BUILD file of {@code deleted} is gone. */
  private String[] remainingTargets(String[] all, Set<Integer> users, String deleted)
      throws Exception {
    var broken = new HashSet<String>();
    for (int user : users) {
      broken.add(all[user]);
    }
    // A load from the deleted package fails, and so does each user of the package that loads.
    boolean changed = true;
    while (changed) {
      changed = false;
      for (String target : all) {
        String build = Files.readString(buildFileOf(target, deleted));
        boolean isBroken =
            build.contains("'//" + deleted + ":v.bzl'")
                || broken.stream().anyMatch(b -> build.contains("'" + b + "'"));
        if (isBroken && broken.add(target)) {
          changed = true;
        }
      }
    }
    return Arrays.stream(all).filter(t -> !broken.contains(t)).toArray(String[]::new);
  }

  /** The BUILD file of {@code target}, or an empty file if that is the deleted one. */
  private Path buildFileOf(String target, String deleted) {
    String pkg = target.substring(2, target.indexOf(':'));
    return workspacePath(pkg.equals(deleted) ? "rules/BUILD" : pkg + "/BUILD");
  }

  /** Asserts that the last build and an uncached cold build have the same outputs. */
  private void assertCachedOutputsMatchUncached(String... targets) throws Exception {
    ImmutableList<String> cached = outputs(targets);
    getSkyframeExecutor().resetEvaluator();
    addOptions(OFF_MODE_OPTION);
    buildTarget(targets);
    assertThat(cached).containsExactlyElementsIn(outputs(targets)).inOrder();
  }

  private ImmutableList<String> outputs(String... targets) throws Exception {
    var outputs = ImmutableList.<String>builder();
    for (String target : targets) {
      outputs.add(readContentAsLatin1String(getOnlyElement(getArtifacts(target))));
    }
    return outputs.build();
  }
}
