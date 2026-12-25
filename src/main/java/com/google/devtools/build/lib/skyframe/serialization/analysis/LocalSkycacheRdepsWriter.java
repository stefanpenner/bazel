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

import com.google.common.collect.ImmutableSet;
import com.google.common.flogger.GoogleLogger;
import com.google.devtools.build.lib.actions.ActionAnalysisMetadata;
import com.google.devtools.build.lib.actions.ActionExecutionMetadata;
import com.google.devtools.build.lib.actions.Artifact;
import com.google.devtools.build.lib.analysis.AspectValue;
import com.google.devtools.build.lib.analysis.ConfiguredTarget;
import com.google.devtools.build.lib.analysis.FileProvider;
import com.google.devtools.build.lib.analysis.configuredtargets.RuleConfiguredTarget;
import com.google.devtools.build.lib.cmdline.Label;
import com.google.devtools.build.lib.cmdline.PackageIdentifier;
import com.google.devtools.build.lib.collect.nestedset.NestedSet;
import com.google.devtools.build.lib.packages.AggregatingAttributeMapper;
import com.google.devtools.build.lib.packages.BuildType;
import com.google.devtools.build.lib.packages.NoSuchTargetException;
import com.google.devtools.build.lib.packages.Package;
import com.google.devtools.build.lib.packages.RawAttributeMapper;
import com.google.devtools.build.lib.packages.Rule;
import com.google.devtools.build.lib.packages.Target;
import com.google.devtools.build.lib.skyframe.AbstractNestedFileOpNodes;
import com.google.devtools.build.lib.skyframe.AspectKeyCreator.AspectKey;
import com.google.devtools.build.lib.skyframe.ConfiguredTargetKey;
import com.google.devtools.build.lib.skyframe.DirectoryListingKey;
import com.google.devtools.build.lib.skyframe.FileKey;
import com.google.devtools.build.lib.skyframe.FileOpNodeOrFuture;
import com.google.devtools.build.lib.skyframe.FileOpNodeOrFuture.FileExistenceKey;
import com.google.devtools.build.lib.skyframe.FileOpNodeOrFuture.FileOpNode;
import com.google.devtools.build.lib.skyframe.PackageValue;
import com.google.devtools.build.lib.skyframe.RuleConfiguredTargetValue;
import com.google.devtools.build.lib.util.StringEncoding;
import com.google.devtools.build.lib.vfs.Root;
import com.google.devtools.build.skyframe.InMemoryGraph;
import com.google.devtools.build.skyframe.InMemoryNodeEntry;
import com.google.devtools.build.skyframe.SkyKey;
import com.google.devtools.build.skyframe.SkyValue;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.DirectoryStream;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.time.Instant;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.concurrent.atomic.AtomicLong;
import java.util.zip.CRC32;
import javax.annotation.Nullable;

/**
 * Emits the language-neutral {@code SKR1} reverse-dependency index directly from Skyframe RAM
 * during {@code SKY5} upload (~50-150 ms in-JVM, zero extra Bazel commands).
 *
 * <p>Binary format matches {@code bazel-delta/src/skr1.rs} byte-for-byte:
 *
 * <ul>
 *   <li>Layer 1 — Actions ({@code NestedSet<Artifact>} DAG + outputs + TreeArtifact + no-cache +
 *       pruned/declared inputs + target tags/manual/mq-barrier/test_suite).
 *   <li>Layer 2 — Analysis {@code FileDeps} ({@code BUILD} / {@code .bzl} from Skyframe {@link
 *       FileOpNode}).
 *   <li>Layer 3 — Analysis {@code ListingDeps} ({@code glob()} dirs from Skyframe {@link
 *       DirectoryListingKey}).
 *   <li>Layer 4 — External repos ({@code external/<repo>/...}) and C++ {@code -I} include roots.
 * </ul>
 */
final class LocalSkycacheRdepsWriter {

  private static final GoogleLogger logger = GoogleLogger.forEnclosingClass();

  private static final byte[] TGR1_MAGIC = new byte[] {'T', 'G', 'R', '1'};
  private static final int TGR1_VERSION = 1;
  /**
   * Allocation-free unsigned UTF-8 byte-order comparator (100% identical to
   * {@code Arrays.compareUnsigned(a.getBytes(UTF_8), b.getBytes(UTF_8))}, falling back only if a
   * UTF-16 surrogate/high-BMP char >= 0xD800 is encountered).
   */
  private static final Comparator<String> UTF8_ORDER =
      (a, b) -> {
        int lenA = a.length();
        int lenB = b.length();
        int lim = Math.min(lenA, lenB);
        for (int i = 0; i < lim; i++) {
          char ca = a.charAt(i);
          char cb = b.charAt(i);
          if (ca != cb) {
            if (ca < 0xD800 && cb < 0xD800) {
              return ca - cb;
            }
            return Arrays.compareUnsigned(a.getBytes(UTF_8), b.getBytes(UTF_8));
          }
        }
        return lenA - lenB;
      };
  private static final AtomicLong PUBLISH_SEQ = new AtomicLong(0);

  static final int FEAT_FILE_DEPS = 1 << 0;
  static final int FEAT_LISTING_DEPS = 1 << 1;
  static final int FEAT_DECLARED_OVERLAY = 1 << 2;
  static final int FEAT_INCLUDE_ROOTS = 1 << 3;
  static final int FEAT_TARGET_META = 1 << 4;
  static final int FEAT_WORKSPACE_COMPLETE = 1 << 5;

  static final int TARGET_IS_TEST = 1 << 0;
  static final int TARGET_IS_MANUAL = 1 << 1;
  static final int TARGET_IS_MQ_BARRIER = 1 << 2;
  static final int TARGET_IS_MQ_ALWAYS_VERIFY = 1 << 3;
  static final int TARGET_IS_MQ_IGNORE_AFFECTED = 1 << 4;
  static final int TARGET_IS_TEST_SUITE = 1 << 5;
  static final int TARGET_DISCOVERS_INPUTS = 1 << 6;

  static final byte ART_IS_TREE = 1 << 0;
  static final byte ACT_DISCOVERS_INPUTS = 1 << 0;
  static final byte ACT_NO_CACHE = 1 << 1;

  private LocalSkycacheRdepsWriter() {}

  private static final class TargetRecord {
    final String label;
    final int pkgId;
    final String ruleClass;
    int flags;
    final List<String> tags;

    TargetRecord(String label, int pkgId, String ruleClass, int flags, List<String> tags) {
      this.label = label;
      this.pkgId = pkgId;
      this.ruleClass = ruleClass;
      this.flags = flags;
      this.tags = tags;
    }
  }

  private static final class ActionRecord {
    final int targetId;
    final String mnemonic;
    final boolean discoversInputs;
    final boolean isNoCache;
    final int[] outputs;

    ActionRecord(
        int targetId, String mnemonic, boolean discoversInputs, boolean isNoCache, int[] outputs) {
      this.targetId = targetId;
      this.mnemonic = mnemonic;
      this.discoversInputs = discoversInputs;
      this.isNoCache = isNoCache;
      this.outputs = outputs;
    }
  }

  /**
   * Returns true iff {@code patterns} is a purely additive target pattern list that includes the
   * full main-repo universe ({@code //...}, {@code //...:*}, or {@code //...:all}) with no negative
   * exclusions.
   */
  static boolean isWorkspaceCompleteTargetPatterns(Collection<String> patterns) {
    if (patterns == null || patterns.isEmpty()) {
      return false;
    }
    boolean hasAll = false;
    for (String raw : patterns) {
      if (raw == null) {
        return false;
      }
      String trimmed = raw.trim();
      if (trimmed.isEmpty() || trimmed.startsWith("-")) {
        return false;
      }
      if (trimmed.equals("//...")
          || trimmed.equals("//...:*")
          || trimmed.equals("//...:all")
          || trimmed.equals("...")) {
        hasAll = true;
      }
    }
    return hasAll;
  }

  /**
   * Builds a complete {@code SKR1} v2 binary byte array directly from the in-memory Skyframe graph
   * and {@link FileOpNodeMemoizingLookup} during {@code SKY5} upload.
   */
  static byte[] buildSkr1Bytes(
      InMemoryGraph graph,
      ImmutableSet<SkyKey> selectedKeys,
      @Nullable FileOpNodeMemoizingLookup fileOpNodes,
      String baselineSha,
      String flagsHash)
      throws InterruptedException {
    return buildSkr1Bytes(
        graph, selectedKeys, fileOpNodes, baselineSha, flagsHash, /* workspaceComplete= */ false);
  }

  /**
   * Builds a complete {@code SKR1} v2 binary byte array directly from the in-memory Skyframe graph
   * and {@link FileOpNodeMemoizingLookup} during {@code SKY5} upload, optionally certifying {@link
   * #FEAT_WORKSPACE_COMPLETE}.
   */
  static byte[] buildSkr1Bytes(
      InMemoryGraph graph,
      ImmutableSet<SkyKey> selectedKeys,
      @Nullable FileOpNodeMemoizingLookup fileOpNodes,
      String baselineSha,
      String flagsHash,
      boolean workspaceComplete)
      throws InterruptedException {
    long t0 = System.nanoTime();
    // 1. Collect ALL RuleConfiguredTargetValues (across all configs/transitions, e.g. wasm32/exec),
    //    AspectValues (so aspect-generated actions never break artifact chains), and external
    //    bridge actions (so main -> external -> main chains never break).
    TreeSet<String> pkgSet = new TreeSet<>();
    TreeMap<String, List<ConfiguredTargetKey>> mainTargets = new TreeMap<>();
    Map<String, List<RuleConfiguredTargetValue>> targetValues = new HashMap<>();
    Map<String, List<ActionAnalysisMetadata>> aspectActionsByMainLabel = new HashMap<>();
    List<ActionAnalysisMetadata> externalBridgeActions = new ArrayList<>();

    for (SkyKey key : selectedKeys) {
      if (key instanceof ConfiguredTargetKey ctKey) {
        Label label = ctKey.getLabel();
        if (label == null) {
          continue;
        }
        InMemoryNodeEntry entry = graph.getIfPresent(ctKey);
        if (entry == null || !entry.isDone()) {
          continue;
        }
        SkyValue val = entry.getValue();
        if (!(val instanceof RuleConfiguredTargetValue rctv)) {
          continue;
        }
        if (!label.getRepository().isMain()) {
          externalBridgeActions.addAll(rctv.getActions());
          continue;
        }
        String lbl = normalizeMainLabel(label);
        pkgSet.add(label.getPackageName());
        mainTargets.computeIfAbsent(lbl, k -> new ArrayList<>()).add(ctKey);
        targetValues.computeIfAbsent(lbl, k -> new ArrayList<>()).add(rctv);
      } else if (key instanceof AspectKey ak) {
        InMemoryNodeEntry entry = graph.getIfPresent(ak);
        if (entry == null || !entry.isDone()) {
          continue;
        }
        if (!(entry.getValue() instanceof AspectValue av) || av.getActions().isEmpty()) {
          continue;
        }
        Label baseLabel = ak.getBaseConfiguredTargetKey().getLabel();
        if (baseLabel != null && baseLabel.getRepository().isMain()) {
          String lbl = normalizeMainLabel(baseLabel);
          aspectActionsByMainLabel
              .computeIfAbsent(lbl, k -> new ArrayList<>())
              .addAll(av.getActions());
        } else {
          externalBridgeActions.addAll(av.getActions());
        }
      }
    }

    List<String> packages = new ArrayList<>(pkgSet);
    Map<String, Integer> pkgToId = new HashMap<>(packages.size() * 2);
    for (int i = 0; i < packages.size(); i++) {
      pkgToId.put(packages.get(i), i);
    }

    // Collect actual main-repo `Root` objects from PackageValues so workspace root detection works
    // even if the workspace directory itself lives under a path containing `/external/`.
    Set<Root> mainRepoRoots = new HashSet<>();

    // Build Targets table with Rule tags & ruleClass from PackageValue in InMemoryGraph.
    List<TargetRecord> targets = new ArrayList<>(mainTargets.size() + 1);
    Map<String, Integer> labelToTargetId = new HashMap<>(mainTargets.size() * 2);
    Map<String, List<String>> suiteDirectMembers = new HashMap<>();
    for (Map.Entry<String, List<ConfiguredTargetKey>> e : mainTargets.entrySet()) {
      String lbl = e.getKey();
      ConfiguredTargetKey ctKey = e.getValue().get(0);
      Label label = ctKey.getLabel();
      int pkgId = pkgToId.getOrDefault(label.getPackageName(), 0);

      String ruleClass = "";
      int tflags = 0;
      List<String> tags = new ArrayList<>();

      InMemoryNodeEntry pkgEntry =
          graph.getIfPresent(PackageIdentifier.createInMainRepo(label.getPackageFragment()));
      if (pkgEntry != null && pkgEntry.isDone() && pkgEntry.getValue() instanceof PackageValue pv) {
        Package pkg = pv.getPackage();
        Root sourceRoot = pkg.getSourceRoot();
        if (sourceRoot != null) {
          mainRepoRoots.add(sourceRoot);
        }
        try {
          Target t = pkg.getTarget(label.getName());
          if (t instanceof Rule rule) {
            ruleClass = rule.getRuleClass();
            if (ruleClass.endsWith("_test") || ruleClass.equals("test_suite")) {
              tflags |= TARGET_IS_TEST;
            }
            if (ruleClass.equals("test_suite")) {
              tflags |= TARGET_IS_TEST_SUITE;
              List<String> normMembers = extractSuiteDirectMembers(rule);
              if (!normMembers.isEmpty()) {
                suiteDirectMembers.put(lbl, normMembers);
              }
            }
            Set<String> rawTags = rule.getRuleTags();
            if (rawTags != null && !rawTags.isEmpty()) {
              tags = new ArrayList<>(rawTags);
              Collections.sort(tags);
              for (String tag : tags) {
                switch (tag) {
                  case "manual" -> tflags |= TARGET_IS_MANUAL;
                  case "mq-barrier" -> tflags |= TARGET_IS_MQ_BARRIER;
                  case "mq-always-verify" -> tflags |= TARGET_IS_MQ_ALWAYS_VERIFY;
                  case "mq-ignore-affected" -> tflags |= TARGET_IS_MQ_IGNORE_AFFECTED;
                  default -> {}
                }
              }
            }
          }
        } catch (NoSuchTargetException ignored) {
          // Fallback to ConfiguredTarget rule class below.
        }
      }
      if (ruleClass.isEmpty()) {
        ConfiguredTarget ct = targetValues.get(lbl).get(0).getConfiguredTarget();
        if (ct instanceof RuleConfiguredTarget rct) {
          ruleClass = rct.getRuleClassString();
          if (ruleClass.endsWith("_test")) {
            tflags |= TARGET_IS_TEST;
          }
        }
      }

      int tid = targets.size();
      labelToTargetId.put(lbl, tid);
      targets.add(new TargetRecord(lbl, pkgId, ruleClass, tflags, tags));
    }
    // Bazel expands `test_suite` targets during target-pattern loading before analysis, so
    // `test_suite` rules often have no `ConfiguredTargetKey` in `selectedKeys` even though their
    // `PackageValue` is loaded in Skyframe. Scan loaded main-repo packages for `test_suite` rules
    // AND exact package-level BUILD/.bzl load dependencies so downstream packages never falsely
    // inherit upstream BUILD/.bzl/glob() invalidations!
    Set<Integer> loadedPkgIds = new HashSet<>(pkgToId.size() * 2);
    Map<String, TreeSet<Integer>> pkgDirectFileDeps = new HashMap<>();
    for (Map.Entry<String, Integer> pe : pkgToId.entrySet()) {
      String pkgName = pe.getKey();
      int pkgId = pe.getValue();
      InMemoryNodeEntry pkgEntry =
          graph.getIfPresent(PackageIdentifier.createInMainRepo(pkgName));
      if (pkgEntry == null
          || !pkgEntry.isDone()
          || !(pkgEntry.getValue() instanceof PackageValue pv)) {
        continue;
      }
      Package pkg = pv.getPackage();
      loadedPkgIds.add(pkgId);
      if (pkg.getFilename() != null) {
        String buildRel =
            StringEncoding.internalToUnicode(
                pkg.getFilename().getRootRelativePath().getPathString());
        if (!buildRel.isEmpty()) {
          pkgDirectFileDeps.computeIfAbsent(buildRel, k -> new TreeSet<>()).add(pkgId);
        }
      }
      for (Label bzl : pkg.getDeclarations().getOrComputeTransitivelyLoadedStarlarkFiles()) {
        if (bzl.getRepository().isMain()) {
          String bp = bzl.getPackageName();
          String bzlRel = bp.isEmpty() ? bzl.getName() : bp + "/" + bzl.getName();
          pkgDirectFileDeps.computeIfAbsent(bzlRel, k -> new TreeSet<>()).add(pkgId);
        }
      }
      for (Rule rule : pkg.getTargets(Rule.class)) {
        if (!rule.getRuleClass().equals("test_suite")) {
          continue;
        }
        String suiteLbl = normalizeMainLabel(rule.getLabel());
        if (!labelToTargetId.containsKey(suiteLbl)) {
          int tflags = TARGET_IS_TEST | TARGET_IS_TEST_SUITE;
          List<String> tags = new ArrayList<>();
          Set<String> rawTags = rule.getRuleTags();
          if (rawTags != null && !rawTags.isEmpty()) {
            tags.addAll(rawTags);
            Collections.sort(tags);
            for (String tag : tags) {
              switch (tag) {
                case "manual" -> tflags |= TARGET_IS_MANUAL;
                case "mq-barrier" -> tflags |= TARGET_IS_MQ_BARRIER;
                case "mq-always-verify" -> tflags |= TARGET_IS_MQ_ALWAYS_VERIFY;
                case "mq-ignore-affected" -> tflags |= TARGET_IS_MQ_IGNORE_AFFECTED;
                default -> {}
              }
            }
          }
          int tid = targets.size();
          labelToTargetId.put(suiteLbl, tid);
          targets.add(new TargetRecord(suiteLbl, pkgId, "test_suite", tflags, tags));
        }
        if (!suiteDirectMembers.containsKey(suiteLbl)) {
          List<String> normMembers = extractSuiteDirectMembers(rule);
          if (!normMembers.isEmpty()) {
            suiteDirectMembers.put(suiteLbl, normMembers);
          }
        }
      }
    }
    // Record rule-to-rule forwarding edges (`filegroup`, `alias`, etc.) from loaded packages.
    // These ignore `InputFile`s (like `//crates/x:Cargo.toml`) so `filegroup` chains propagate
    // without leaking cross-package `InputFile` FileOpNode noise onto `mq-barrier` targets!
    Map<Integer, TreeSet<Integer>> candidateForwardingRdeps = new HashMap<>();
    for (String pkgName : pkgToId.keySet()) {
      InMemoryNodeEntry pkgEntry =
          graph.getIfPresent(PackageIdentifier.createInMainRepo(pkgName));
      if (pkgEntry == null
          || !pkgEntry.isDone()
          || !(pkgEntry.getValue() instanceof PackageValue pv)) {
        continue;
      }
      for (Rule rule : pv.getPackage().getTargets(Rule.class)) {
        Integer tid = labelToTargetId.get(normalizeMainLabel(rule.getLabel()));
        if (tid == null) {
          continue;
        }
        int consumerTid = tid;
        AggregatingAttributeMapper.of(rule)
            .visitAllLabels(
                (attr, depLabel) -> {
                  if (depLabel != null && depLabel.getRepository().isMain()) {
                    Integer depTid = labelToTargetId.get(normalizeMainLabel(depLabel));
                    if (depTid != null && depTid != consumerTid) {
                      candidateForwardingRdeps
                          .computeIfAbsent(depTid, k -> new TreeSet<>())
                          .add(consumerTid);
                    }
                  }
                });
      }
    }
    // Transitively expand test_suite membership and tag members with `skr1:suite=<suite>` so
    // `--include-suite` and `mq-impact --universe <suite>` bypass `manual` cleanly.
    for (String suiteLbl : suiteDirectMembers.keySet()) {
      String suiteTag = "skr1:suite=" + suiteLbl;
      Set<String> visited = new HashSet<>();
      ArrayDeque<String> queue = new ArrayDeque<>();
      visited.add(suiteLbl);
      queue.add(suiteLbl);
      while (!queue.isEmpty()) {
        String cur = queue.poll();
        List<String> children = suiteDirectMembers.get(cur);
        if (children == null) {
          continue;
        }
        for (String child : children) {
          if (visited.add(child)) {
            queue.add(child);
            Integer childTid = labelToTargetId.get(child);
            if (childTid != null) {
              TargetRecord tr = targets.get(childTid);
              if ((tr.flags & TARGET_IS_TEST_SUITE) == 0 && !tr.tags.contains(suiteTag)) {
                tr.tags.add(suiteTag);
              }
            }
          }
        }
      }
    }
    // Sentinel non-main target ID for external bridge actions (filtered out from `//` results).
    // Also route any aspect actions whose base main target wasn't selected directly to the bridge.
    for (Map.Entry<String, List<ActionAnalysisMetadata>> ae : aspectActionsByMainLabel.entrySet()) {
      if (!labelToTargetId.containsKey(ae.getKey())) {
        externalBridgeActions.addAll(ae.getValue());
      }
    }
    int extBridgeTid = -1;
    if (!externalBridgeActions.isEmpty()) {
      extBridgeTid = targets.size();
      targets.add(
          new TargetRecord(
              "@external//:bridge", 0, "external_bridge", TARGET_IS_MANUAL, Collections.emptyList()));
    }

    // 2. Invert Actions + NestedSet<Artifact> DAG in O(unique NestedSet nodes + actions).
    long tCollectEnd = System.nanoTime();
    Map<String, Integer> pathToArtId = new HashMap<>(16384);
    List<String> artPaths = new ArrayList<>(16384);
    List<Boolean> artIsTree = new ArrayList<>(16384);

    // NestedSet.toNode() allocates a new Node wrapper per call whose equals/hashCode delegates to
    // the underlying children array — MUST use HashMap (never IdentityHashMap!) to deduplicate DAGs.
    Map<NestedSet.Node, Integer> nodeToDsId = new HashMap<>(16384);
    List<List<Integer>> artToDsAdj = new ArrayList<>(16384);
    List<List<Integer>> dsToParentsAdj = new ArrayList<>(16384);
    List<List<Integer>> dsToActionsAdj = new ArrayList<>(16384);
    List<List<Integer>> declaredDsToActionsAdj = new ArrayList<>(16384);
    List<ActionRecord> actions = new ArrayList<>(8192);
    Set<ActionDedupeKey> seenActions = new HashSet<>(16384);

    for (Map.Entry<String, List<RuleConfiguredTargetValue>> e : targetValues.entrySet()) {
      int tid = labelToTargetId.get(e.getKey());
      boolean anyAction = false;
      List<ActionAnalysisMetadata> targetActs = new ArrayList<>();
      for (RuleConfiguredTargetValue rctv : e.getValue()) {
        targetActs.addAll(rctv.getActions());
      }
      List<ActionAnalysisMetadata> aspectActs = aspectActionsByMainLabel.get(e.getKey());
      if (aspectActs != null) {
        targetActs.addAll(aspectActs);
      }
      for (ActionAnalysisMetadata act : targetActs) {
        anyAction = true;
        if ("TestRunner".equals(act.getMnemonic())) {
          targets.get(tid).flags |= TARGET_IS_TEST;
        }
        recordAction(
            tid,
            act,
            false,
            pathToArtId,
            artPaths,
            artIsTree,
            nodeToDsId,
            artToDsAdj,
            dsToParentsAdj,
            dsToActionsAdj,
            declaredDsToActionsAdj,
            actions,
            seenActions);
      }
      // P0-4: Check `FilesToBuild` per configured target independently of action count across
      // other configurations/aspects, and always for `build_test` rules.
      boolean isBuildTest = targets.get(tid).ruleClass.contains("build_test");
      for (RuleConfiguredTargetValue rctv : e.getValue()) {
        if (!rctv.getActions().isEmpty() && !isBuildTest) {
          continue;
        }
        FileProvider fp = rctv.getConfiguredTarget().getProvider(FileProvider.class);
        if (fp != null && !fp.getFilesToBuild().isEmpty()) {
          int dsId =
              registerNestedSet(
                  fp.getFilesToBuild(),
                  nodeToDsId,
                  pathToArtId,
                  artPaths,
                  artIsTree,
                  artToDsAdj,
                  dsToParentsAdj,
                  dsToActionsAdj,
                  declaredDsToActionsAdj);
          if (dsId >= 0) {
            ActionDedupeKey key =
                new ActionDedupeKey(tid, "FilesToBuild", false, false, new int[0], dsId, -1);
            if (seenActions.add(key)) {
              int actId = actions.size();
              actions.add(new ActionRecord(tid, "FilesToBuild", false, false, new int[0]));
              dsToActionsAdj.get(dsId).add(actId);
            }
          }
        }
      }
    }

    // Bridge external repo actions (and external aspect actions) so main -> external -> main
    // artifact flows remain connected, WITH schedulingDependencies + declared overlay!
    if (extBridgeTid >= 0) {
      for (ActionAnalysisMetadata act : externalBridgeActions) {
        recordAction(
            extBridgeTid,
            act,
            true,
            pathToArtId,
            artPaths,
            artIsTree,
            nodeToDsId,
            artToDsAdj,
            dsToParentsAdj,
            dsToActionsAdj,
            declaredDsToActionsAdj,
            actions,
            seenActions);
      }
    }

    int depSetCount = dsToParentsAdj.size();

    // 3. Extract Layer 2 (FileDeps: BUILD / .bzl), Layer 3 (ListingDeps: glob() dirs), and
    //    Starlark-only external repo FileKeys directly from FileOpNodeMemoizingLookup in O(V + E).
    long tActionsEnd = System.nanoTime();
    TreeMap<String, TreeSet<Integer>> fileDepPkgs = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> fileDepTargets = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> listingDirPkgs = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> listingDirTargets = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> extRepoFileOpTargets = new TreeMap<>();
    boolean hasFileOps = false;
    boolean fileOpsComplete = (fileOpNodes != null);
    long tMaterializeEnd = tActionsEnd;

    if (fileOpNodes != null) {
      // Materialize FileOpNode DAG in parallel across all CPU cores BEFORE traversing it
      // (eliminates 3-6 s single-threaded computeNode bottleneck in both stage_skr1 and prime).
      var unusedMatErrors = fileOpNodes.materializeNodeGraph(selectedKeys);
      tMaterializeEnd = System.nanoTime();

      IdentityHashMap<FileOpNode, Integer> opToId = new IdentityHashMap<>(16384);
      List<List<Integer>> opToChildren = new ArrayList<>(16384);
      List<Integer> opInDegList = new ArrayList<>(16384);
      List<BitSet> opReachTids = new ArrayList<>(16384);
      TreeMap<String, List<Integer>> buildBzlLeafOps = new TreeMap<>();
      TreeMap<String, List<Integer>> listingLeafOps = new TreeMap<>();
      TreeMap<String, List<Integer>> extRepoLeafOps = new TreeMap<>();
      ArrayDeque<FileOpNode> stack = new ArrayDeque<>(4096);
      int totalTargets = targets.size();

      for (Map.Entry<String, List<ConfiguredTargetKey>> e : mainTargets.entrySet()) {
        int tid = labelToTargetId.get(e.getKey());
        for (ConfiguredTargetKey ctKey : e.getValue()) {
          FileOpNodeOrFuture nodeOrFuture = fileOpNodes.computeNode(ctKey);
          FileOpNode rootOp = resolveFileOpNode(nodeOrFuture);
          if (rootOp == null) {
            fileOpsComplete = false;
            continue;
          }
          hasFileOps = true;
          int rootId =
              internFileOpNodeTopDown(rootOp, opToId, opToChildren, opInDegList, opReachTids, stack);
          BitSet bs = opReachTids.get(rootId);
          if (bs == null) {
            bs = new BitSet(totalTargets);
            opReachTids.set(rootId, bs);
          }
          bs.set(tid);
        }
      }

      // Walk the FileOpNode DAG once iteratively to build forward edges, in-degrees, & leaf seeds.
      while (!stack.isEmpty()) {
        FileOpNode popped = stack.pop();
        int curId = opToId.get(popped);
        // The index lists every target that an edit can reach, so it does not distinguish a
        // dependency on the existence of a file from one on its contents.
        FileOpNode cur = popped instanceof FileExistenceKey existence ? existence.file() : popped;
        if (cur instanceof FileKey fk) {
          Root root = fk.argument().getRoot();
          if (isMainRepoRoot(root, mainRepoRoots)) {
            String rel =
                StringEncoding.internalToUnicode(fk.argument().getRootRelativePath().getPathString());
            if (!rel.isEmpty() && isBuildOrBzl(rel)) {
              buildBzlLeafOps.computeIfAbsent(rel, k -> new ArrayList<>()).add(curId);
            }
          } else {
            String extRepo = externalRepoFromRoot(root);
            if (extRepo != null) {
              extRepoLeafOps.computeIfAbsent(extRepo, k -> new ArrayList<>()).add(curId);
            }
          }
        } else if (cur instanceof DirectoryListingKey dlk) {
          Root root = dlk.argument().getRoot();
          if (isMainRepoRoot(root, mainRepoRoots)) {
            String rel =
                StringEncoding.internalToUnicode(
                    dlk.argument().getRootRelativePath().getPathString());
            listingLeafOps.computeIfAbsent(rel, k -> new ArrayList<>()).add(curId);
          }
        } else if (cur instanceof AbstractNestedFileOpNodes nested) {
          int cnt = nested.analysisDependenciesCount();
          List<Integer> children = opToChildren.get(curId);
          for (int i = 0; i < cnt; i++) {
            FileOpNode child = nested.getAnalysisDependency(i);
            int childId =
                internFileOpNodeTopDown(
                    child, opToId, opToChildren, opInDegList, opReachTids, stack);
            children.add(childId);
            opInDegList.set(childId, opInDegList.get(childId) + 1);
          }
        } else {
          // Unknown/remote FileOpNode (e.g. hybrid download+upload RemoteFileOpNode) -> incomplete!
          fileOpsComplete = false;
        }
      }

      // Single O(V + E) top-down BitSet propagation replaces ~1,500 separate full-DAG reverse BFS
      // traversals. Internal nodes free their BitSet immediately after propagating to children.
      int totalOps = opToChildren.size();
      int[] opInDeg = new int[totalOps];
      ArrayDeque<Integer> topoQ = new ArrayDeque<>(Math.min(totalOps, 4096));
      for (int i = 0; i < totalOps; i++) {
        int d = opInDegList.get(i);
        opInDeg[i] = d;
        if (d == 0) {
          topoQ.add(i);
        }
      }
      while (!topoQ.isEmpty()) {
        int u = topoQ.poll();
        BitSet uBits = opReachTids.get(u);
        List<Integer> children = opToChildren.get(u);
        if (!children.isEmpty()) {
          if (uBits != null && !uBits.isEmpty()) {
            for (int v : children) {
              BitSet vBits = opReachTids.get(v);
              if (vBits == null) {
                opReachTids.set(v, (BitSet) uBits.clone());
              } else {
                vBits.or(uBits);
              }
              if (--opInDeg[v] == 0) {
                topoQ.add(v);
              }
            }
          } else {
            for (int v : children) {
              if (--opInDeg[v] == 0) {
                topoQ.add(v);
              }
            }
          }
          // Internal node is never queried as a leaf; release its BitSet immediately.
          opReachTids.set(u, null);
        }
      }

      BitSet mergedHits = new BitSet(totalTargets);
      for (Map.Entry<String, List<Integer>> e : buildBzlLeafOps.entrySet()) {
        mergedHits.clear();
        for (int leafId : e.getValue()) {
          BitSet b = opReachTids.get(leafId);
          if (b != null) {
            mergedHits.or(b);
          }
        }
        if (!mergedHits.isEmpty()) {
          TreeSet<Integer> hitPkgs = fileDepPkgs.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          TreeSet<Integer> hitTgtSet =
              fileDepTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          TreeSet<Integer> directPkgs = pkgDirectFileDeps.get(e.getKey());
          if (directPkgs != null) {
            hitPkgs.addAll(directPkgs);
          }
          boolean exactBuildPkg = false;
          if (isBuildFile(e.getKey())) {
            Integer ownerPid = pkgToId.get(parentDir(e.getKey()));
            if (ownerPid != null) {
              hitPkgs.add(ownerPid);
              exactBuildPkg = loadedPkgIds.contains(ownerPid);
            }
          }
          if (!exactBuildPkg) {
            for (int tid = mergedHits.nextSetBit(0);
                tid >= 0;
                tid = mergedHits.nextSetBit(tid + 1)) {
              hitTgtSet.add(tid);
              if (!loadedPkgIds.contains(targets.get(tid).pkgId)) {
                hitPkgs.add(targets.get(tid).pkgId);
              }
            }
          }
        }
      }

      for (Map.Entry<String, List<Integer>> e : listingLeafOps.entrySet()) {
        mergedHits.clear();
        for (int leafId : e.getValue()) {
          BitSet b = opReachTids.get(leafId);
          if (b != null) {
            mergedHits.or(b);
          }
        }
        if (!mergedHits.isEmpty()) {
          TreeSet<Integer> hitPkgs =
              listingDirPkgs.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          TreeSet<Integer> hitTgtSet =
              listingDirTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          // Bazel `glob()` never crosses subpackage boundaries: only the owning package of `dir`
          // evaluates `glob()` on `dir`. When `ownerPid` is loaded, rule-forwarding edges in
          // `target_rdeps` propagate `filegroup`/rule consumers without leaking `InputFile`-only
          // cross-package FileOpNode hits (e.g. `//crates/x:Cargo.toml` -> `//:mq_barrier_inputs`).
          int ownerPid = findOwnerPkgId(stripTrailingSlashes(e.getKey()), pkgToId);
          if (ownerPid >= 0) {
            hitPkgs.add(ownerPid);
          }
          if (ownerPid < 0 || !loadedPkgIds.contains(ownerPid)) {
            for (int tid = mergedHits.nextSetBit(0);
                tid >= 0;
                tid = mergedHits.nextSetBit(tid + 1)) {
              hitTgtSet.add(tid);
            }
          }
        }
      }

      for (Map.Entry<String, List<Integer>> e : extRepoLeafOps.entrySet()) {
        mergedHits.clear();
        for (int leafId : e.getValue()) {
          BitSet b = opReachTids.get(leafId);
          if (b != null) {
            mergedHits.or(b);
          }
        }
        if (!mergedHits.isEmpty()) {
          TreeSet<Integer> tgtSet =
              extRepoFileOpTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          for (int tid = mergedHits.nextSetBit(0);
              tid >= 0;
              tid = mergedHits.nextSetBit(tid + 1)) {
            tgtSet.add(tid);
          }
        }
      }
    }
    // Always ensure package BUILD / BUILD.bazel entries exist for every known main-repo package.
    for (int tid = 0; tid < targets.size(); tid++) {
      if (!targets.get(tid).label.startsWith("//")) {
        continue;
      }
      int pkgId = targets.get(tid).pkgId;
      String pkg = packages.get(pkgId);
      for (String base : new String[] {"BUILD", "BUILD.bazel"}) {
        String bp = pkg.isEmpty() ? base : pkg + "/" + base;
        fileDepPkgs.computeIfAbsent(bp, k -> new TreeSet<>()).add(pkgId);
        fileDepTargets.computeIfAbsent(bp, k -> new TreeSet<>()).add(tid);
      }
    }

    // 4. Compute Layer 4 ExtRepos (`external/<repo>/...` & `bazel-out/.../external/<repo>/...`)
    //    and C++ IncludeRoots (walking BOTH active AND declared depsets).
    long tFileOpsEnd = System.nanoTime();
    TreeMap<String, List<Integer>> extRepoArtSeeds = new TreeMap<>();
    TreeMap<String, List<Integer>> incRootArtSeeds = new TreeMap<>();
    for (int aid = 0; aid < artPaths.size(); aid++) {
      String p = artPaths.get(aid);
      String extRepo = externalRepoFromExecPath(p);
      if (extRepo != null) {
        extRepoArtSeeds.computeIfAbsent(extRepo, k -> new ArrayList<>()).add(aid);
      } else if (isHeaderPath(p) && !p.startsWith("bazel-out/")) {
        // Record all ancestor directories up to workspace root `""` (Bazel's `-iquote .`).
        String dir = parentDir(p);
        while (dir != null) {
          incRootArtSeeds.computeIfAbsent(dir, k -> new ArrayList<>()).add(aid);
          dir = dir.isEmpty() ? null : parentDir(dir);
        }
      }
    }

    // S6: Keep ONLY direct external artifact seeds (not full transitive BFS!) + analysis-level
    // external FileOp targets; `encodeTgr1` contracts them directly to first-retained main targets.
    TreeMap<String, TreeSet<Integer>> includeRootTargets = new TreeMap<>();
    if (!incRootArtSeeds.isEmpty()) {
      int[] artVisited = new int[artPaths.size()];
      int[] dsVisited = new int[depSetCount];
      int[] actVisited = new int[actions.size()];
      int bfsStamp = 0;
      ArrayDeque<Integer> artQ = new ArrayDeque<>(256);
      ArrayDeque<Integer> dsQ = new ArrayDeque<>(256);
      for (Map.Entry<String, List<Integer>> e : incRootArtSeeds.entrySet()) {
        bfsStamp++;
        TreeSet<Integer> tids =
            bfsDiscoveringTargets(
                e.getValue(),
                artToDsAdj,
                dsToParentsAdj,
                dsToActionsAdj,
                declaredDsToActionsAdj,
                actions,
                artVisited,
                dsVisited,
                actVisited,
                bfsStamp,
                artQ,
                dsQ);
        if (!tids.isEmpty()) {
          includeRootTargets.put(e.getKey(), tids);
        }
      }
    }

    int featureFlags = FEAT_TARGET_META | FEAT_INCLUDE_ROOTS;
    if (fileOpNodes != null && fileOpsComplete) {
      featureFlags |= FEAT_FILE_DEPS;
      if (hasFileOps) {
        featureFlags |= FEAT_LISTING_DEPS;
      }
    } else if (fileOpNodes == null) {
      // Without FileOpNodes, only package BUILD files exist (never claim complete `.bzl` coverage).
    }
    if (declaredDsToActionsAdj.stream().anyMatch(l -> !l.isEmpty())) {
      featureFlags |= FEAT_DECLARED_OVERLAY;
    }
    if (workspaceComplete) {
      featureFlags |= FEAT_WORKSPACE_COMPLETE;
    }

    long tIncEnd = System.nanoTime();
    byte[] encoded =
        encodeTgr1(
            featureFlags,
            Instant.now().getEpochSecond(),
            baselineSha,
            flagsHash,
            packages,
            targets,
            suiteDirectMembers,
            candidateForwardingRdeps,
            artPaths,
            artIsTree,
            depSetCount,
            artToDsAdj,
            dsToParentsAdj,
            dsToActionsAdj,
            declaredDsToActionsAdj,
            actions,
            fileDepPkgs,
            fileDepTargets,
            listingDirPkgs,
            listingDirTargets,
            extRepoArtSeeds,
            extRepoFileOpTargets,
            includeRootTargets);
    long tEnd = System.nanoTime();
    logger.atInfo().log(
        "SKR1 phases: collect=%dms actions=%dms materialize=%dms fileOpsDag=%dms incRoots=%dms"
            + " encodeTgr1=%dms (targets=%d actions=%d arts=%d depsets=%d bytes=%d)",
        (tCollectEnd - t0) / 1_000_000L,
        (tActionsEnd - tCollectEnd) / 1_000_000L,
        (tMaterializeEnd - tActionsEnd) / 1_000_000L,
        (tFileOpsEnd - tMaterializeEnd) / 1_000_000L,
        (tIncEnd - tFileOpsEnd) / 1_000_000L,
        (tEnd - tIncEnd) / 1_000_000L,
        targets.size(),
        actions.size(),
        artPaths.size(),
        depSetCount,
        encoded.length);
    return encoded;
  }

  /** P0-7: Extracts both explicit `tests` and implicit `$implicit_tests` suite members. */
  private static List<String> extractSuiteDirectMembers(Rule rule) {
    RawAttributeMapper mapper = RawAttributeMapper.of(rule);
    TreeSet<String> normMembers = new TreeSet<>(UTF8_ORDER);
    for (String attr : new String[] {"tests", "$implicit_tests"}) {
      if (!mapper.has(attr, BuildType.LABEL_LIST)) {
        continue;
      }
      if (!mapper.isConfigurable(attr)) {
        List<Label> memberLabels = mapper.get(attr, BuildType.LABEL_LIST);
        if (memberLabels != null) {
          for (Label ml : memberLabels) {
            if (ml != null && ml.getRepository().isMain()) {
              normMembers.add(normalizeMainLabel(ml));
            }
          }
        }
      } else {
        mapper.visitLabels(
            attr,
            ml -> {
              if (ml != null && ml.getRepository().isMain()) {
                normMembers.add(normalizeMainLabel(ml));
              }
            });
      }
    }
    return new ArrayList<>(normMembers);
  }

  /**
   * Atomically publishes {@code <cacheRoot>/baselines/<manifestId>/{rdeps.skr1, manifest.json}}
   * and flips {@code <cacheRoot>/baselines/latest/<safeKey>} symlink.
   */
  static Path publishBaselineDir(
      Path cacheRoot,
      String manifestFileId,
      String baselineSha,
      String flagsHash,
      byte[] skr1Bytes)
      throws IOException {
    Path baselinesDir = cacheRoot.resolve("baselines");
    Path latestDir = baselinesDir.resolve("latest");
    Path tmpDir = cacheRoot.resolve("tmp");
    Files.createDirectories(baselinesDir);
    Files.createDirectories(latestDir);
    Files.createDirectories(tmpDir);

    long seq = PUBLISH_SEQ.getAndIncrement();
    String dirId = manifestFileId;
    Path finalDir = baselinesDir.resolve(dirId);
    // Immutable per-publish directory: never delete a live directory in place before rename!
    if (Files.exists(finalDir, LinkOption.NOFOLLOW_LINKS)) {
      dirId = manifestFileId + "-" + ProcessHandle.current().pid() + "-" + seq;
      finalDir = baselinesDir.resolve(dirId);
    }

    Path stageDir =
        tmpDir.resolve("baseline-" + dirId + "-" + ProcessHandle.current().pid() + "-" + seq);
    deleteRecursivelyIfExists(stageDir);
    Files.createDirectories(stageDir);

    Path skr1Path = stageDir.resolve("rdeps.skr1");
    writeAndFsync(skr1Path, skr1Bytes);

    String manifestJson =
        String.format(
            "{\n"
                + "  \"format\": \"TGR1\",\n"
                + "  \"version\": %d,\n"
                + "  \"manifest_id\": \"%s\",\n"
                + "  \"baseline_sha\": \"%s\",\n"
                + "  \"flags_hash\": \"%s\",\n"
                + "  \"rdeps_file\": \"rdeps.skr1\",\n"
                + "  \"rdeps_bytes\": %d\n"
                + "}\n",
            TGR1_VERSION,
            escapeJson(dirId),
            escapeJson(baselineSha),
            escapeJson(flagsHash),
            skr1Bytes.length);
    writeAndFsync(stageDir.resolve("manifest.json"), manifestJson.getBytes(UTF_8));

    Files.move(stageDir, finalDir, StandardCopyOption.ATOMIC_MOVE);

    String safeKey =
        flagsHash.isEmpty() ? "default" : flagsHash.replaceAll("[^A-Za-z0-9_-]", "_");
    if (safeKey.length() > 24) {
      safeKey = safeKey.substring(0, 24);
    }
    Path linkPath = latestDir.resolve(safeKey);
    Path tmpLink =
        latestDir.resolve("." + safeKey + ".tmp." + ProcessHandle.current().pid() + "." + seq);
    Files.deleteIfExists(tmpLink);
    Files.createSymbolicLink(tmpLink, Path.of("..", dirId));
    Files.move(tmpLink, linkPath, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);

    return finalDir.resolve("rdeps.skr1");
  }

  /**
   * Atomically writes {@code skr1Bytes} to {@code targetPath} (fsynced temp file + atomic rename)
   * without touching any {@code baselines/latest/*} symlink. Used for pre-push baseline staging.
   */
  static void writeAtomicFile(Path targetPath, byte[] skr1Bytes) throws IOException {
    Path abs = targetPath.toAbsolutePath();
    Path parent = abs.getParent();
    if (parent != null) {
      Files.createDirectories(parent);
    }
    long seq = PUBLISH_SEQ.getAndIncrement();
    String baseName = abs.getFileName().toString();
    Path tmpPath =
        (parent != null ? parent : Path.of("."))
            .resolve("." + baseName + ".tmp." + ProcessHandle.current().pid() + "." + seq);
    try {
      writeAndFsync(tmpPath, skr1Bytes);
      Files.move(
          tmpPath,
          abs,
          StandardCopyOption.ATOMIC_MOVE,
          StandardCopyOption.REPLACE_EXISTING);
    } finally {
      Files.deleteIfExists(tmpPath);
    }
  }

  private static void writeAndFsync(Path path, byte[] data) throws IOException {
    try (FileChannel ch =
        FileChannel.open(
            path,
            StandardOpenOption.CREATE,
            StandardOpenOption.TRUNCATE_EXISTING,
            StandardOpenOption.WRITE)) {
      ByteBuffer buf = ByteBuffer.wrap(data);
      while (buf.hasRemaining()) {
        ch.write(buf);
      }
      ch.force(true);
    }
  }

  /**
   * Prunes expired {@code <cacheRoot>/baselines/<oldId>/} directories not in {@code retainIds} and
   * not currently targeted by any {@code baselines/latest/*} symlink.
   */
  static int pruneBaselinesExcept(Path cacheRoot, Set<String> retainIds) throws IOException {
    Path baselinesDir = cacheRoot.resolve("baselines");
    if (!Files.isDirectory(baselinesDir, LinkOption.NOFOLLOW_LINKS)) {
      return 0;
    }
    Set<String> effectiveRetain = new HashSet<>(retainIds);
    Path latestDir = baselinesDir.resolve("latest");
    if (Files.isDirectory(latestDir, LinkOption.NOFOLLOW_LINKS)) {
      try (DirectoryStream<Path> latestStream = Files.newDirectoryStream(latestDir)) {
        for (Path link : latestStream) {
          if (Files.isSymbolicLink(link)) {
            Path target = Files.readSymbolicLink(link);
            Path targetName = target.getFileName();
            if (targetName != null) {
              effectiveRetain.add(targetName.toString());
            }
          }
        }
      }
    }
    int pruned = 0;
    try (DirectoryStream<Path> stream = Files.newDirectoryStream(baselinesDir)) {
      for (Path entry : stream) {
        String name = entry.getFileName().toString();
        if ("latest".equals(name) || effectiveRetain.contains(name)) {
          continue;
        }
        deleteRecursivelyIfExists(entry);
        pruned++;
      }
    }
    return pruned;
  }

  private static void deleteRecursivelyIfExists(Path p) throws IOException {
    if (!Files.exists(p, LinkOption.NOFOLLOW_LINKS)) {
      return;
    }
    if (Files.isDirectory(p, LinkOption.NOFOLLOW_LINKS)) {
      try (DirectoryStream<Path> ds = Files.newDirectoryStream(p)) {
        for (Path child : ds) {
          deleteRecursivelyIfExists(child);
        }
      }
    }
    Files.deleteIfExists(p);
  }

  private static int internArtifact(
      Artifact a,
      Map<String, Integer> pathToArtId,
      List<String> artPaths,
      List<Boolean> artIsTree,
      List<List<Integer>> artToDsAdj) {
    String p = StringEncoding.internalToUnicode(a.getExecPathString());
    Integer existing = pathToArtId.get(p);
    if (existing != null) {
      if (a.isTreeArtifact()) {
        artIsTree.set(existing, true);
      }
      return existing;
    }
    int id = artPaths.size();
    pathToArtId.put(p, id);
    artPaths.add(p);
    artIsTree.add(a.isTreeArtifact());
    artToDsAdj.add(new ArrayList<>());
    return id;
  }

  private static int registerNestedSet(
      NestedSet<Artifact> set,
      Map<NestedSet.Node, Integer> nodeToDsId,
      Map<String, Integer> pathToArtId,
      List<String> artPaths,
      List<Boolean> artIsTree,
      List<List<Integer>> artToDsAdj,
      List<List<Integer>> dsToParentsAdj,
      List<List<Integer>> dsToActionsAdj,
      List<List<Integer>> declaredDsToActionsAdj) {
    if (set.isEmpty()) {
      return -1;
    }
    NestedSet.Node node = set.toNode();
    Integer existing = nodeToDsId.get(node);
    if (existing != null) {
      return existing;
    }
    int dsId = dsToParentsAdj.size();
    nodeToDsId.put(node, dsId);
    dsToParentsAdj.add(new ArrayList<>());
    dsToActionsAdj.add(new ArrayList<>());
    declaredDsToActionsAdj.add(new ArrayList<>());

    for (Artifact direct : set.getLeaves()) {
      int aid = internArtifact(direct, pathToArtId, artPaths, artIsTree, artToDsAdj);
      artToDsAdj.get(aid).add(dsId);
    }
    for (NestedSet<Artifact> child : set.getNonLeaves()) {
      int childId =
          registerNestedSet(
              child,
              nodeToDsId,
              pathToArtId,
              artPaths,
              artIsTree,
              artToDsAdj,
              dsToParentsAdj,
              dsToActionsAdj,
              declaredDsToActionsAdj);
      if (childId >= 0) {
        dsToParentsAdj.get(childId).add(dsId);
      }
    }
    return dsId;
  }

  @Nullable
  private static FileOpNode resolveFileOpNode(@Nullable FileOpNodeOrFuture nodeOrFuture)
      throws InterruptedException {
    if (nodeOrFuture == null) {
      return null;
    }
    if (nodeOrFuture instanceof FileOpNode n) {
      return n;
    }
    if (nodeOrFuture instanceof FileOpNodeOrFuture.FutureFileOpNode f) {
      try {
        FileOpNodeOrFuture.FileOpNodeOrEmpty resolved = f.get();
        return resolved instanceof FileOpNode n ? n : null;
      } catch (Exception ignored) {
        return null;
      }
    }
    return null;
  }

  private static int internFileOpNodeTopDown(
      FileOpNode node,
      IdentityHashMap<FileOpNode, Integer> opToId,
      List<List<Integer>> opToChildren,
      List<Integer> opInDegList,
      List<BitSet> opReachTids,
      ArrayDeque<FileOpNode> stack) {
    Integer existing = opToId.get(node);
    if (existing != null) {
      return existing;
    }
    int id = opToChildren.size();
    opToId.put(node, id);
    opToChildren.add(new ArrayList<>(2));
    opInDegList.add(0);
    opReachTids.add(null);
    stack.push(node);
    return id;
  }

  private static final class ActionDedupeKey {
    final int targetId;
    final String mnemonic;
    final boolean discovers;
    final boolean isNoCache;
    final int[] outputs;
    final int activeDs;
    final int schedDs;
    final int hash;

    ActionDedupeKey(
        int targetId,
        String mnemonic,
        boolean discovers,
        boolean isNoCache,
        int[] outputs,
        int activeDs,
        int schedDs) {
      this.targetId = targetId;
      this.mnemonic = mnemonic;
      this.discovers = discovers;
      this.isNoCache = isNoCache;
      this.outputs = outputs;
      this.activeDs = activeDs;
      this.schedDs = schedDs;
      int h = targetId * 31 + mnemonic.hashCode();
      h = h * 31 + (discovers ? 1 : 0);
      h = h * 31 + (isNoCache ? 1 : 0);
      h = h * 31 + Arrays.hashCode(outputs);
      h = h * 31 + activeDs;
      h = h * 31 + schedDs;
      this.hash = h;
    }

    @Override
    public int hashCode() {
      return hash;
    }

    @Override
    public boolean equals(Object o) {
      if (!(o instanceof ActionDedupeKey other)) {
        return false;
      }
      return targetId == other.targetId
          && discovers == other.discovers
          && isNoCache == other.isNoCache
          && activeDs == other.activeDs
          && schedDs == other.schedDs
          && mnemonic.equals(other.mnemonic)
          && Arrays.equals(outputs, other.outputs);
    }
  }

  private static void recordAction(
      int tid,
      ActionAnalysisMetadata act,
      boolean requireOutputs,
      Map<String, Integer> pathToArtId,
      List<String> artPaths,
      List<Boolean> artIsTree,
      Map<NestedSet.Node, Integer> nodeToDsId,
      List<List<Integer>> artToDsAdj,
      List<List<Integer>> dsToParentsAdj,
      List<List<Integer>> dsToActionsAdj,
      List<List<Integer>> declaredDsToActionsAdj,
      List<ActionRecord> actions,
      Set<ActionDedupeKey> seenActions) {
    List<Integer> outList = new ArrayList<>();
    for (Artifact out : act.getOutputs()) {
      outList.add(internArtifact(out, pathToArtId, artPaths, artIsTree, artToDsAdj));
    }
    if (requireOutputs && outList.isEmpty()) {
      return;
    }
    int[] outArr = outList.stream().mapToInt(Integer::intValue).sorted().distinct().toArray();
    boolean discovers = act instanceof ActionExecutionMetadata aem && aem.discoversInputs();
    boolean isNoCache =
        act.getExecutionInfo().containsKey("no-cache")
            || act.getExecutionInfo().containsKey("no-remote-cache");
    boolean inputsUnknown = act instanceof ActionExecutionMetadata aem && !aem.inputsKnown();
    NestedSet<Artifact> activeInputs = inputsUnknown ? act.getOriginalInputs() : act.getInputs();
    int activeDs =
        registerNestedSet(
            activeInputs,
            nodeToDsId,
            pathToArtId,
            artPaths,
            artIsTree,
            artToDsAdj,
            dsToParentsAdj,
            dsToActionsAdj,
            declaredDsToActionsAdj);
    int schedDs = -1;
    if (inputsUnknown || discovers) {
      schedDs =
          registerNestedSet(
              act.getSchedulingDependencies(),
              nodeToDsId,
              pathToArtId,
              artPaths,
              artIsTree,
              artToDsAdj,
              dsToParentsAdj,
              dsToActionsAdj,
              declaredDsToActionsAdj);
    }
    ActionDedupeKey dedupeKey =
        new ActionDedupeKey(tid, act.getMnemonic(), discovers, isNoCache, outArr, activeDs, schedDs);
    if (!seenActions.add(dedupeKey)) {
      return;
    }
    int actId = actions.size();
    actions.add(new ActionRecord(tid, act.getMnemonic(), discovers, isNoCache, outArr));
    if (activeDs >= 0) {
      dsToActionsAdj.get(activeDs).add(actId);
    }
    if (inputsUnknown && schedDs >= 0) {
      dsToActionsAdj.get(schedDs).add(actId);
    }
    if (discovers) {
      int origDs =
          registerNestedSet(
              act.getOriginalInputs(),
              nodeToDsId,
              pathToArtId,
              artPaths,
              artIsTree,
              artToDsAdj,
              dsToParentsAdj,
              dsToActionsAdj,
              declaredDsToActionsAdj);
      if (origDs >= 0 && origDs != activeDs) {
        declaredDsToActionsAdj.get(origDs).add(actId);
      }
      if (schedDs >= 0) {
        declaredDsToActionsAdj.get(schedDs).add(actId);
      }
      // P0-2: Also capture `allowedDerivedInputs` (e.g. C++ additionalPrunableHeaders/modules).
      if (act instanceof com.google.devtools.build.lib.actions.Action a) {
        int derivedDs =
            registerNestedSet(
                a.getAllowedDerivedInputs(),
                nodeToDsId,
                pathToArtId,
                artPaths,
                artIsTree,
                artToDsAdj,
                dsToParentsAdj,
                dsToActionsAdj,
                declaredDsToActionsAdj);
        if (derivedDs >= 0 && derivedDs != activeDs) {
          declaredDsToActionsAdj.get(derivedDs).add(actId);
        }
      }
    }
  }

  private record CompactedArtifacts(
      List<String> artPaths,
      List<Boolean> artIsTree,
      List<List<Integer>> artToDsAdj,
      List<ActionRecord> actions) {}

  private static CompactedArtifacts compactExternalLeavesAndDerivedPaths(
      List<String> artPaths,
      List<Boolean> artIsTree,
      List<List<Integer>> artToDsAdj,
      List<ActionRecord> actions) {
    int nArt = artPaths.size();
    boolean[] isOutput = new boolean[nArt];
    for (ActionRecord a : actions) {
      for (int out : a.outputs) {
        if (out >= 0 && out < nArt) {
          isOutput[out] = true;
        }
      }
    }
    int[] oldToNew = new int[nArt];
    Arrays.fill(oldToNew, -1);
    List<String> newPaths = new ArrayList<>(nArt);
    List<Boolean> newIsTree = new ArrayList<>(nArt);
    List<List<Integer>> newArtToDs = new ArrayList<>(nArt);
    for (int i = 0; i < nArt; i++) {
      String p = artPaths.get(i);
      boolean isExtLeaf = !isOutput[i] && (p.startsWith("external/") || p.startsWith("../"));
      if (isExtLeaf) {
        continue;
      }
      int newId = newPaths.size();
      oldToNew[i] = newId;
      newPaths.add(p.startsWith("bazel-out/") ? "" : p);
      newIsTree.add(artIsTree.get(i));
      newArtToDs.add(artToDsAdj.get(i));
    }
    List<ActionRecord> newActions = new ArrayList<>(actions.size());
    for (ActionRecord a : actions) {
      int count = 0;
      for (int out : a.outputs) {
        if (out >= 0 && out < nArt && oldToNew[out] >= 0) {
          count++;
        }
      }
      int[] remapped = new int[count];
      int k = 0;
      for (int out : a.outputs) {
        if (out >= 0 && out < nArt && oldToNew[out] >= 0) {
          remapped[k++] = oldToNew[out];
        }
      }
      newActions.add(
          new ActionRecord(a.targetId, a.mnemonic, a.discoversInputs, a.isNoCache, remapped));
    }
    return new CompactedArtifacts(newPaths, newIsTree, newArtToDs, newActions);
  }

  private static boolean isMainRepoRoot(Root root, Set<Root> mainRepoRoots) {
    if (!mainRepoRoots.isEmpty()) {
      return mainRepoRoots.contains(root);
    }
    com.google.devtools.build.lib.vfs.Path rootPath = root.asPath();
    if (rootPath == null) {
      return false;
    }
    String s = rootPath.getPathString();
    return !s.contains("/external/") && !s.endsWith("/external");
  }

  @Nullable
  private static String externalRepoFromRoot(Root root) {
    com.google.devtools.build.lib.vfs.Path rootPath = root.asPath();
    if (rootPath == null) {
      return null;
    }
    String s = StringEncoding.internalToUnicode(rootPath.getPathString());
    int idx = s.lastIndexOf("/external/");
    if (idx < 0) {
      return null;
    }
    String rest = s.substring(idx + "/external/".length());
    int slash = rest.indexOf('/');
    String repo = slash >= 0 ? rest.substring(0, slash) : rest;
    return repo.isEmpty() ? null : repo;
  }

  private static TreeSet<Integer> reverseBfsFileOps(
      List<Integer> seeds,
      List<List<Integer>> opToParents,
      List<List<Integer>> opToDirectTids,
      int[] visitedStamp,
      int stamp,
      ArrayDeque<Integer> q) {
    TreeSet<Integer> hitTids = new TreeSet<>();
    q.clear();
    for (int seed : seeds) {
      if (visitedStamp[seed] != stamp) {
        visitedStamp[seed] = stamp;
        q.add(seed);
      }
    }
    while (!q.isEmpty()) {
      int cur = q.poll();
      List<Integer> tids = opToDirectTids.get(cur);
      if (!tids.isEmpty()) {
        hitTids.addAll(tids);
      }
      for (int parent : opToParents.get(cur)) {
        if (visitedStamp[parent] != stamp) {
          visitedStamp[parent] = stamp;
          q.add(parent);
        }
      }
    }
    return hitTids;
  }

  private static TreeSet<Integer> bfsDiscoveringTargets(
      List<Integer> seedArts,
      List<List<Integer>> artToDs,
      List<List<Integer>> dsToParents,
      List<List<Integer>> dsToActions,
      List<List<Integer>> declaredDsToActions,
      List<ActionRecord> actions,
      int[] artVisited,
      int[] dsVisited,
      int[] actVisited,
      int stamp,
      ArrayDeque<Integer> artQ,
      ArrayDeque<Integer> dsQ) {
    artQ.clear();
    dsQ.clear();
    TreeSet<Integer> tids = new TreeSet<>();
    for (int a : seedArts) {
      if (artVisited[a] != stamp) {
        artVisited[a] = stamp;
        artQ.add(a);
      }
    }
    while (true) {
      while (!artQ.isEmpty()) {
        int a = artQ.poll();
        for (int ds : artToDs.get(a)) {
          if (dsVisited[ds] != stamp) {
            dsVisited[ds] = stamp;
            dsQ.add(ds);
          }
        }
      }
      if (dsQ.isEmpty()) {
        break;
      }
      while (!dsQ.isEmpty()) {
        int ds = dsQ.poll();
        for (int p : dsToParents.get(ds)) {
          if (dsVisited[p] != stamp) {
            dsVisited[p] = stamp;
            dsQ.add(p);
          }
        }
        for (int actId : dsToActions.get(ds)) {
          if (actVisited[actId] != stamp) {
            actVisited[actId] = stamp;
            ActionRecord ar = actions.get(actId);
            if (ar.discoversInputs) {
              tids.add(ar.targetId);
            }
            for (int out : ar.outputs) {
              if (artVisited[out] != stamp) {
                artVisited[out] = stamp;
                artQ.add(out);
              }
            }
          }
        }
        for (int actId : declaredDsToActions.get(ds)) {
          if (actVisited[actId] != stamp) {
            actVisited[actId] = stamp;
            ActionRecord ar = actions.get(actId);
            if (ar.discoversInputs) {
              tids.add(ar.targetId);
            }
            for (int out : ar.outputs) {
              if (artVisited[out] != stamp) {
                artVisited[out] = stamp;
                artQ.add(out);
              }
            }
          }
        }
      }
    }
    return tids;
  }

  private static BitSet getOrCreateBitSet(BitSet[] table, int idx, int initialBits) {
    BitSet bs = table[idx];
    if (bs == null) {
      bs = new BitSet(initialBits);
      table[idx] = bs;
    }
    return bs;
  }

  /**
   * Collapses the inverted action/DepSetOfFiles graph into the compact {@code TGR1} v1
   * target-only reverse graph (~50x smaller on disk, matches {@code bazel-delta/src/tgr1.rs}
   * byte-for-byte with unsigned UTF-8 key ordering, P0-1 {@code pruned_rdeps}, P0-3 full external
   * contraction, and S4 direct {@code suite_members} CSR).
   */
  static byte[] encodeTgr1(
      int featureFlags,
      long createdAtSecs,
      String baselineSha,
      String flagsHash,
      List<String> oldPackages,
      List<TargetRecord> oldTargets,
      Map<String, List<String>> suiteDirectMembers,
      Map<Integer, TreeSet<Integer>> candidateForwardingRdeps,
      List<String> artPaths,
      List<Boolean> artIsTree,
      int depSetCount,
      List<List<Integer>> artToDs,
      List<List<Integer>> dsToParents,
      List<List<Integer>> dsToActions,
      List<List<Integer>> declaredDsToActions,
      List<ActionRecord> actions,
      TreeMap<String, TreeSet<Integer>> fileDepPkgs,
      TreeMap<String, TreeSet<Integer>> fileDepTargets,
      TreeMap<String, TreeSet<Integer>> listingDirPkgs,
      TreeMap<String, TreeSet<Integer>> listingDirTargets,
      TreeMap<String, List<Integer>> extRepoArtSeeds,
      TreeMap<String, TreeSet<Integer>> extRepoFileOpTargets,
      TreeMap<String, TreeSet<Integer>> includeRootTargets) {
    int numOld = oldTargets.size();

    // 1. UTF-8 strictly sorted packages (P0-16).
    TreeSet<String> pkgSet = new TreeSet<>(UTF8_ORDER);
    pkgSet.addAll(oldPackages);
    if (pkgSet.isEmpty() && numOld > 0) {
      pkgSet.add("");
    }
    List<String> packages = new ArrayList<>(pkgSet);
    Map<String, Integer> pkgToNew = new HashMap<>(packages.size() * 2);
    for (int i = 0; i < packages.size(); i++) {
      pkgToNew.put(packages.get(i), i);
    }
    int[] oldPkgToNew = new int[oldPackages.size()];
    for (int i = 0; i < oldPackages.size(); i++) {
      oldPkgToNew[i] = pkgToNew.getOrDefault(oldPackages.get(i), 0);
    }

    // 2. Retain main-repo targets (`//...`) and strip synthetic `skr1:suite=` tags (S4).
    int[] oldToNew = new int[numOld];
    Arrays.fill(oldToNew, -1);
    List<TargetRecord> targets = new ArrayList<>(numOld);
    Map<String, Integer> lblToNew = new HashMap<>(numOld * 2);
    for (int i = 0; i < numOld; i++) {
      TargetRecord t = oldTargets.get(i);
      if (!t.label.startsWith("//")) {
        continue;
      }
      int nid = targets.size();
      oldToNew[i] = nid;
      lblToNew.put(t.label, nid);
      int newPkg = (t.pkgId >= 0 && t.pkgId < oldPkgToNew.length) ? oldPkgToNew[t.pkgId] : 0;
      List<String> cleanTags = new ArrayList<>();
      for (String tag : t.tags) {
        if (!tag.startsWith("skr1:suite=")) {
          cleanTags.add(tag);
        }
      }
      int flags = t.flags & 0x3F;
      if (t.ruleClass.equals("test_suite")) {
        flags |= TARGET_IS_TEST_SUITE;
      }
      targets.add(new TargetRecord(t.label, newPkg, t.ruleClass, flags, cleanTags));
    }
    int numNew = targets.size();

    for (ActionRecord act : actions) {
      if (act.discoversInputs && act.targetId >= 0 && act.targetId < numOld) {
        int nid = oldToNew[act.targetId];
        if (nid >= 0) {
          targets.get(nid).flags |= TARGET_DISCOVERS_INPUTS;
        }
      }
    }

    // 3. Direct `suite_members` CSR (S4 + P0-7).
    List<List<Integer>> suiteAdj = new ArrayList<>(numNew);
    for (int i = 0; i < numNew; i++) {
      suiteAdj.add(new ArrayList<>());
    }
    for (Map.Entry<String, List<String>> se : suiteDirectMembers.entrySet()) {
      Integer suiteId = lblToNew.get(se.getKey());
      if (suiteId == null) {
        continue;
      }
      TreeSet<Integer> mems = new TreeSet<>();
      for (String mLbl : se.getValue()) {
        Integer mid = lblToNew.get(mLbl);
        if (mid != null && !mid.equals(suiteId)) {
          mems.add(mid);
        }
      }
      suiteAdj.set(suiteId, new ArrayList<>(mems));
    }

    // 4. Top-down DepSetOfFiles propagation -> old target IDs (active & pruned) using BitSet.
    BitSet[] dsActive = new BitSet[depSetCount];
    BitSet[] dsPruned = new BitSet[depSetCount];
    List<List<Integer>> dsChildren = new ArrayList<>(depSetCount);
    int[] dsInDeg = new int[depSetCount];
    for (int i = 0; i < depSetCount; i++) {
      dsChildren.add(new ArrayList<>());
    }
    for (int child = 0; child < depSetCount; child++) {
      for (int parent : dsToParents.get(child)) {
        if (parent >= 0 && parent < depSetCount) {
          dsChildren.get(parent).add(child);
          dsInDeg[child]++;
        }
      }
      List<Integer> activeActs = dsToActions.get(child);
      if (!activeActs.isEmpty()) {
        BitSet bs = new BitSet(numOld);
        for (int aid : activeActs) {
          if (aid >= 0 && aid < actions.size()) {
            bs.set(actions.get(aid).targetId);
          }
        }
        if (!bs.isEmpty()) {
          dsActive[child] = bs;
        }
      }
      List<Integer> prunedActs = declaredDsToActions.get(child);
      if (!prunedActs.isEmpty()) {
        BitSet bs = new BitSet(numOld);
        for (int aid : prunedActs) {
          if (aid >= 0 && aid < actions.size()) {
            bs.set(actions.get(aid).targetId);
          }
        }
        if (!bs.isEmpty()) {
          dsPruned[child] = bs;
        }
      }
    }
    ArrayDeque<Integer> dsQ = new ArrayDeque<>();
    for (int i = 0; i < depSetCount; i++) {
      if (dsInDeg[i] == 0) {
        dsQ.add(i);
      }
    }
    while (!dsQ.isEmpty()) {
      int parent = dsQ.poll();
      BitSet pa = dsActive[parent];
      BitSet pp = dsPruned[parent];
      for (int child : dsChildren.get(parent)) {
        if (pa != null) {
          BitSet ca = dsActive[child];
          if (ca == null) {
            dsActive[child] = (BitSet) pa.clone();
          } else {
            ca.or(pa);
          }
        }
        if (pp != null) {
          BitSet cp = dsPruned[child];
          if (cp == null) {
            dsPruned[child] = (BitSet) pp.clone();
          } else {
            cp.or(pp);
          }
        }
        if (--dsInDeg[child] == 0) {
          dsQ.add(child);
        }
      }
    }

    // 5. Build old-target edges + leaf file/tree maps using BitSet.
    int nArt = artPaths.size();
    List<List<Integer>> artProducers = new ArrayList<>(nArt);
    for (int i = 0; i < nArt; i++) {
      artProducers.add(null);
    }
    for (ActionRecord act : actions) {
      for (int outArt : act.outputs) {
        if (outArt >= 0 && outArt < nArt) {
          List<Integer> pList = artProducers.get(outArt);
          if (pList == null) {
            pList = new ArrayList<>(2);
            artProducers.set(outArt, pList);
          }
          pList.add(act.targetId);
        }
      }
    }

    BitSet[] oldActiveRdeps = new BitSet[numOld];
    BitSet[] oldPrunedRdeps = new BitSet[numOld];
    // Bridge actionless forwarding rules (`filegroup`, `alias`, etc.) into `oldActiveRdeps` so
    // `glob()`-backed filegroups propagate to downstream consumers without InputFile FileOp leaks.
    boolean[] hasActions = new boolean[numOld];
    for (ActionRecord act : actions) {
      if (act.targetId >= 0 && act.targetId < numOld) {
        hasActions[act.targetId] = true;
      }
    }
    for (Map.Entry<Integer, TreeSet<Integer>> fe : candidateForwardingRdeps.entrySet()) {
      int depTid = fe.getKey();
      if (depTid >= 0 && depTid < numOld) {
        String rc = oldTargets.get(depTid).ruleClass;
        if (!hasActions[depTid] || rc.equals("filegroup") || rc.equals("alias")) {
          BitSet oar = getOrCreateBitSet(oldActiveRdeps, depTid, numOld);
          for (int c : fe.getValue()) {
            oar.set(c);
          }
        }
      }
    }
    TreeMap<String, BitSet> rawFileActive = new TreeMap<>(UTF8_ORDER);
    TreeMap<String, BitSet> rawFilePruned = new TreeMap<>(UTF8_ORDER);
    TreeMap<String, BitSet> rawTreeActive = new TreeMap<>(UTF8_ORDER);
    BitSet actCons = new BitSet(numOld);
    BitSet pruCons = new BitSet(numOld);

    for (int artId = 0; artId < nArt; artId++) {
      actCons.clear();
      pruCons.clear();
      for (int ds : artToDs.get(artId)) {
        if (ds >= 0 && ds < depSetCount) {
          BitSet da = dsActive[ds];
          if (da != null) {
            actCons.or(da);
          }
          BitSet dp = dsPruned[ds];
          if (dp != null) {
            pruCons.or(dp);
          }
        }
      }
      if (!pruCons.isEmpty() && !actCons.isEmpty()) {
        pruCons.andNot(actCons);
      }
      List<Integer> prods = artProducers.get(artId);
      if (prods != null) {
        boolean hasAct = !actCons.isEmpty();
        boolean hasPru = !pruCons.isEmpty();
        for (int prod : prods) {
          if (hasAct) {
            BitSet oar = getOrCreateBitSet(oldActiveRdeps, prod, numOld);
            oar.or(actCons);
            oar.clear(prod);
          }
          if (hasPru) {
            BitSet opr = getOrCreateBitSet(oldPrunedRdeps, prod, numOld);
            opr.or(pruCons);
            opr.clear(prod);
          }
        }
      }
      String path = artPaths.get(artId);
      // Skip `bazel-out/` derived paths and `external/` paths (extRepos are indexed in Layer 4,
      // and derived outputs are already linked via `oldActiveRdeps` / `oldPrunedRdeps`).
      if (!path.isEmpty() && !path.startsWith("bazel-out/") && externalRepoFromExecPath(path) == null) {
        if (artIsTree.get(artId)) {
          String norm = stripTrailingSlashes(path);
          if (!actCons.isEmpty()) {
            rawTreeActive.computeIfAbsent(norm, k -> new BitSet(numOld)).or(actCons);
          }
        } else {
          if (!actCons.isEmpty()) {
            rawFileActive.computeIfAbsent(path, k -> new BitSet(numOld)).or(actCons);
          }
          if (!pruCons.isEmpty()) {
            rawFilePruned.computeIfAbsent(path, k -> new BitSet(numOld)).or(pruCons);
          }
        }
      }
    }

    // 6. P0-3: Memoized contraction of eliminated non-main targets to first retained main targets.
    Map<Integer, int[]> memoActive = new HashMap<>();
    Map<Integer, int[]> memoPruned = new HashMap<>();
    java.util.function.IntFunction<int[]> contractActive =
        oldTid ->
            memoActive.computeIfAbsent(
                oldTid,
                k -> {
                  if (k >= 0 && k < numOld && oldToNew[k] >= 0) {
                    return new int[] {oldToNew[k]};
                  }
                  TreeSet<Integer> ret = new TreeSet<>();
                  Set<Integer> seen = new HashSet<>();
                  ArrayDeque<Integer> q = new ArrayDeque<>();
                  seen.add(k);
                  q.add(k);
                  while (!q.isEmpty()) {
                    int u = q.poll();
                    if (u < 0 || u >= numOld) {
                      continue;
                    }
                    BitSet oar = oldActiveRdeps[u];
                    if (oar != null) {
                      for (int v = oar.nextSetBit(0); v >= 0; v = oar.nextSetBit(v + 1)) {
                        if (v < numOld && oldToNew[v] >= 0) {
                          ret.add(oldToNew[v]);
                        } else if (seen.add(v)) {
                          q.add(v);
                        }
                      }
                    }
                  }
                  return ret.stream().mapToInt(Integer::intValue).toArray();
                });
    java.util.function.IntFunction<int[]> contractPruned =
        oldTid ->
            memoPruned.computeIfAbsent(
                oldTid,
                k -> {
                  if (k >= 0 && k < numOld && oldToNew[k] >= 0) {
                    return new int[0];
                  }
                  Set<Integer> activeSet = new HashSet<>();
                  for (int x : contractActive.apply(k)) {
                    activeSet.add(x);
                  }
                  TreeSet<Integer> ret = new TreeSet<>();
                  Set<Integer> seen = new HashSet<>();
                  ArrayDeque<Integer> q = new ArrayDeque<>();
                  seen.add(k);
                  q.add(k);
                  while (!q.isEmpty()) {
                    int u = q.poll();
                    if (u < 0 || u >= numOld) {
                      continue;
                    }
                    BitSet oar = oldActiveRdeps[u];
                    if (oar != null) {
                      for (int v = oar.nextSetBit(0); v >= 0; v = oar.nextSetBit(v + 1)) {
                        if (v < numOld && oldToNew[v] >= 0) {
                          if (!activeSet.contains(oldToNew[v])) {
                            ret.add(oldToNew[v]);
                          }
                        } else if (seen.add(v)) {
                          q.add(v);
                        }
                      }
                    }
                    BitSet opr = oldPrunedRdeps[u];
                    if (opr != null) {
                      for (int v = opr.nextSetBit(0); v >= 0; v = opr.nextSetBit(v + 1)) {
                        if (v < numOld && oldToNew[v] >= 0) {
                          if (!activeSet.contains(oldToNew[v])) {
                            ret.add(oldToNew[v]);
                          }
                        } else if (seen.add(v)) {
                          q.add(v);
                        }
                      }
                    }
                  }
                  return ret.stream().mapToInt(Integer::intValue).toArray();
                });

    BitSet[] targetRdepsBits = new BitSet[numNew];
    BitSet[] prunedRdepsBits = new BitSet[numNew];
    for (int oldU = 0; oldU < numOld; oldU++) {
      int newU = oldToNew[oldU];
      if (newU < 0) {
        continue;
      }
      BitSet oar = oldActiveRdeps[oldU];
      if (oar != null) {
        for (int oldV = oar.nextSetBit(0); oldV >= 0; oldV = oar.nextSetBit(oldV + 1)) {
          int directNew = oldV < numOld ? oldToNew[oldV] : -1;
          if (directNew >= 0) {
            if (directNew != newU) {
              getOrCreateBitSet(targetRdepsBits, newU, numNew).set(directNew);
            }
          } else {
            for (int r : contractActive.apply(oldV)) {
              if (r != newU) {
                getOrCreateBitSet(targetRdepsBits, newU, numNew).set(r);
              }
            }
            for (int r : contractPruned.apply(oldV)) {
              if (r != newU) {
                getOrCreateBitSet(prunedRdepsBits, newU, numNew).set(r);
              }
            }
          }
        }
      }
      BitSet opr = oldPrunedRdeps[oldU];
      if (opr != null) {
        for (int oldV = opr.nextSetBit(0); oldV >= 0; oldV = opr.nextSetBit(oldV + 1)) {
          int directNew = oldV < numOld ? oldToNew[oldV] : -1;
          if (directNew >= 0) {
            if (directNew != newU) {
              getOrCreateBitSet(prunedRdepsBits, newU, numNew).set(directNew);
            }
          } else {
            for (int r : contractActive.apply(oldV)) {
              if (r != newU) {
                getOrCreateBitSet(prunedRdepsBits, newU, numNew).set(r);
              }
            }
            for (int r : contractPruned.apply(oldV)) {
              if (r != newU) {
                getOrCreateBitSet(prunedRdepsBits, newU, numNew).set(r);
              }
            }
          }
        }
      }
    }
    List<List<Integer>> targetRdepsAdj = new ArrayList<>(numNew);
    List<List<Integer>> prunedRdepsAdj = new ArrayList<>(numNew);
    for (int i = 0; i < numNew; i++) {
      BitSet a = targetRdepsBits[i];
      BitSet p = prunedRdepsBits[i];
      if (p != null && a != null) {
        p.andNot(a);
      }
      targetRdepsAdj.add(bitSetToSortedList(a));
      prunedRdepsAdj.add(bitSetToSortedList(p));
    }

    // 7. Contract leaf seed maps with UTF8_ORDER using BitSet fast-path (avoids 20k TreeSets).
    TreeMap<String, BitSet> filesMap = new TreeMap<>(UTF8_ORDER);
    TreeMap<String, BitSet> prunedFilesMap = new TreeMap<>(UTF8_ORDER);
    for (Map.Entry<String, BitSet> e : rawFileActive.entrySet()) {
      BitSet bs = e.getValue();
      BitSet activeOut = null;
      BitSet prunedOut = null;
      for (int ot = bs.nextSetBit(0); ot >= 0; ot = bs.nextSetBit(ot + 1)) {
        int directNew = ot < numOld ? oldToNew[ot] : -1;
        if (directNew >= 0) {
          if (activeOut == null) {
            activeOut = filesMap.computeIfAbsent(e.getKey(), k -> new BitSet(numNew));
          }
          activeOut.set(directNew);
        } else {
          int[] ca = contractActive.apply(ot);
          if (ca.length > 0) {
            if (activeOut == null) {
              activeOut = filesMap.computeIfAbsent(e.getKey(), k -> new BitSet(numNew));
            }
            for (int r : ca) {
              activeOut.set(r);
            }
          }
          int[] cp = contractPruned.apply(ot);
          if (cp.length > 0) {
            if (prunedOut == null) {
              prunedOut = prunedFilesMap.computeIfAbsent(e.getKey(), k -> new BitSet(numNew));
            }
            for (int r : cp) {
              prunedOut.set(r);
            }
          }
        }
      }
    }
    for (Map.Entry<String, BitSet> e : rawFilePruned.entrySet()) {
      BitSet bs = e.getValue();
      BitSet prunedOut = null;
      for (int ot = bs.nextSetBit(0); ot >= 0; ot = bs.nextSetBit(ot + 1)) {
        int directNew = ot < numOld ? oldToNew[ot] : -1;
        if (directNew >= 0) {
          if (prunedOut == null) {
            prunedOut = prunedFilesMap.computeIfAbsent(e.getKey(), k -> new BitSet(numNew));
          }
          prunedOut.set(directNew);
        } else {
          int[] ca = contractActive.apply(ot);
          if (ca.length > 0) {
            if (prunedOut == null) {
              prunedOut = prunedFilesMap.computeIfAbsent(e.getKey(), k -> new BitSet(numNew));
            }
            for (int r : ca) {
              prunedOut.set(r);
            }
          }
          int[] cp = contractPruned.apply(ot);
          if (cp.length > 0) {
            if (prunedOut == null) {
              prunedOut = prunedFilesMap.computeIfAbsent(e.getKey(), k -> new BitSet(numNew));
            }
            for (int r : cp) {
              prunedOut.set(r);
            }
          }
        }
      }
    }
    prunedFilesMap
        .entrySet()
        .removeIf(
            e -> {
              BitSet active = filesMap.get(e.getKey());
              if (active != null) {
                e.getValue().andNot(active);
              }
              return e.getValue().isEmpty();
            });

    int[][] pkgTargetsArr = new int[packages.size()][];
    {
      int[] pkgCounts = new int[packages.size()];
      for (int i = 0; i < numNew; i++) {
        pkgCounts[targets.get(i).pkgId]++;
      }
      for (int i = 0; i < packages.size(); i++) {
        pkgTargetsArr[i] = new int[pkgCounts[i]];
        pkgCounts[i] = 0;
      }
      for (int i = 0; i < numNew; i++) {
        int pid = targets.get(i).pkgId;
        pkgTargetsArr[pid][pkgCounts[pid]++] = i;
      }
    }
    int[][] rdepsIntAdj = new int[numNew][];
    int[] rdepsInDeg = new int[numNew];
    for (int i = 0; i < numNew; i++) {
      List<Integer> row = targetRdepsAdj.get(i);
      int[] arr = new int[row.size()];
      for (int j = 0; j < arr.length; j++) {
        int v = row.get(j);
        arr[j] = v;
        rdepsInDeg[v]++;
      }
      rdepsIntAdj[i] = arr;
    }
    SeedReducer reducer = new SeedReducer(numNew, pkgTargetsArr, rdepsIntAdj, rdepsInDeg);

    TreeMap<String, TreeSet<Integer>> fdPkgsNew = new TreeMap<>(UTF8_ORDER);
    TreeMap<String, TreeSet<Integer>> fdTgtsNew = new TreeMap<>(UTF8_ORDER);
    for (Map.Entry<String, TreeSet<Integer>> e : fileDepPkgs.entrySet()) {
      TreeSet<Integer> np = fdPkgsNew.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
      for (int op : e.getValue()) {
        if (op >= 0 && op < oldPkgToNew.length) {
          np.add(oldPkgToNew[op]);
        }
      }
      TreeSet<Integer> nt = new TreeSet<>();
      for (int ot : fileDepTargets.getOrDefault(e.getKey(), new TreeSet<>())) {
        for (int r : contractActive.apply(ot)) {
          nt.add(r);
        }
      }
      fdTgtsNew.put(e.getKey(), reducer.reduce(nt, np));
    }

    TreeMap<String, TreeSet<Integer>> dirListPkgs = new TreeMap<>(UTF8_ORDER);
    TreeMap<String, TreeSet<Integer>> dirListTgts = new TreeMap<>(UTF8_ORDER);
    TreeMap<String, TreeSet<Integer>> dirIncTgts = new TreeMap<>(UTF8_ORDER);
    TreeMap<String, TreeSet<Integer>> dirTreeTgts = new TreeMap<>(UTF8_ORDER);
    TreeSet<String> allDirs = new TreeSet<>(UTF8_ORDER);
    for (Map.Entry<String, TreeSet<Integer>> e : listingDirPkgs.entrySet()) {
      String norm = stripTrailingSlashes(e.getKey());
      allDirs.add(norm);
      TreeSet<Integer> np = dirListPkgs.computeIfAbsent(norm, k -> new TreeSet<>());
      for (int op : e.getValue()) {
        if (op >= 0 && op < oldPkgToNew.length) {
          np.add(oldPkgToNew[op]);
        }
      }
      TreeSet<Integer> nt = dirListTgts.computeIfAbsent(norm, k -> new TreeSet<>());
      for (int ot : listingDirTargets.getOrDefault(e.getKey(), new TreeSet<>())) {
        for (int r : contractActive.apply(ot)) {
          nt.add(r);
        }
      }
    }
    for (Map.Entry<String, TreeSet<Integer>> e : dirListTgts.entrySet()) {
      Set<Integer> np = dirListPkgs.getOrDefault(e.getKey(), new TreeSet<>());
      e.setValue(reducer.reduce(e.getValue(), np));
    }
    for (Map.Entry<String, TreeSet<Integer>> e : includeRootTargets.entrySet()) {
      String norm = stripTrailingSlashes(e.getKey());
      allDirs.add(norm);
      TreeSet<Integer> nt = dirIncTgts.computeIfAbsent(norm, k -> new TreeSet<>());
      for (int ot : e.getValue()) {
        for (int r : contractActive.apply(ot)) {
          nt.add(r);
        }
      }
    }
    for (Map.Entry<String, BitSet> e : rawTreeActive.entrySet()) {
      String norm = stripTrailingSlashes(e.getKey());
      allDirs.add(norm);
      TreeSet<Integer> nt = dirTreeTgts.computeIfAbsent(norm, k -> new TreeSet<>());
      BitSet bs = e.getValue();
      for (int ot = bs.nextSetBit(0); ot >= 0; ot = bs.nextSetBit(ot + 1)) {
        for (int r : contractActive.apply(ot)) {
          nt.add(r);
        }
      }
    }

    // S6: Deduplicate DepSets + old targets per external repo before contracting, then reduce
    // redundant transitive targets already covered by `target_rdeps` BFS.
    TreeMap<String, TreeSet<Integer>> extNew = new TreeMap<>(UTF8_ORDER);
    Set<String> allExtRepos = new TreeSet<>(UTF8_ORDER);
    allExtRepos.addAll(extRepoArtSeeds.keySet());
    allExtRepos.addAll(extRepoFileOpTargets.keySet());
    BitSet extOldTgts = new BitSet(numOld);
    for (String repo : allExtRepos) {
      Set<Integer> seenDs = new HashSet<>();
      List<Integer> arts = extRepoArtSeeds.get(repo);
      if (arts != null) {
        for (int artId : arts) {
          for (int ds : artToDs.get(artId)) {
            if (ds >= 0 && ds < depSetCount) {
              seenDs.add(ds);
            }
          }
        }
      }
      extOldTgts.clear();
      for (int ds : seenDs) {
        BitSet da = dsActive[ds];
        if (da != null) {
          extOldTgts.or(da);
        }
        BitSet dp = dsPruned[ds];
        if (dp != null) {
          extOldTgts.or(dp);
        }
      }
      TreeSet<Integer> fileOpTgts = extRepoFileOpTargets.get(repo);
      if (fileOpTgts != null) {
        for (int ot : fileOpTgts) {
          extOldTgts.set(ot);
        }
      }
      TreeSet<Integer> nt = new TreeSet<>();
      for (int ot = extOldTgts.nextSetBit(0); ot >= 0; ot = extOldTgts.nextSetBit(ot + 1)) {
        for (int r : contractActive.apply(ot)) {
          nt.add(r);
        }
        for (int r : contractPruned.apply(ot)) {
          nt.add(r);
        }
      }
      if (!nt.isEmpty()) {
        extNew.put(repo, reducer.reduce(nt, Collections.emptySet()));
      }
    }

    // 8. Intern strings and serialize exact TGR1 v1 binary payload.
    List<String> strings = new ArrayList<>();
    Map<String, Integer> strMap = new HashMap<>();

    int[] pkgSids = new int[packages.size()];
    for (int i = 0; i < packages.size(); i++) {
      pkgSids[i] = internStr(strings, strMap, packages.get(i));
    }
    int[] tgtLblSids = new int[numNew];
    int[] tgtRcSids = new int[numNew];
    List<List<Integer>> tgtTagSids = new ArrayList<>(numNew);
    for (int i = 0; i < numNew; i++) {
      TargetRecord t = targets.get(i);
      tgtLblSids[i] = internStr(strings, strMap, t.label);
      tgtRcSids[i] = internStr(strings, strMap, t.ruleClass);
      List<Integer> ts = new ArrayList<>(t.tags.size());
      for (String tag : t.tags) {
        ts.add(internStr(strings, strMap, tag));
      }
      tgtTagSids.add(ts);
    }

    int[] fileSids = new int[filesMap.size()];
    List<BitSet> fileAdjBits = new ArrayList<>(filesMap.size());
    int idx = 0;
    for (Map.Entry<String, BitSet> e : filesMap.entrySet()) {
      fileSids[idx++] = internStr(strings, strMap, e.getKey());
      fileAdjBits.add(e.getValue());
    }

    int[] pFileSids = new int[prunedFilesMap.size()];
    List<BitSet> pFileAdjBits = new ArrayList<>(prunedFilesMap.size());
    idx = 0;
    for (Map.Entry<String, BitSet> e : prunedFilesMap.entrySet()) {
      pFileSids[idx++] = internStr(strings, strMap, e.getKey());
      pFileAdjBits.add(e.getValue());
    }

    int[] fdSids = new int[fdPkgsNew.size()];
    List<List<Integer>> fdPkgAdj = new ArrayList<>(fdPkgsNew.size());
    List<List<Integer>> fdTgtAdj = new ArrayList<>(fdPkgsNew.size());
    idx = 0;
    for (Map.Entry<String, TreeSet<Integer>> e : fdPkgsNew.entrySet()) {
      fdSids[idx++] = internStr(strings, strMap, e.getKey());
      fdPkgAdj.add(new ArrayList<>(e.getValue()));
      fdTgtAdj.add(new ArrayList<>(fdTgtsNew.getOrDefault(e.getKey(), new TreeSet<>())));
    }

    int[] dirSids = new int[allDirs.size()];
    List<List<Integer>> dLpAdj = new ArrayList<>(allDirs.size());
    List<List<Integer>> dLtAdj = new ArrayList<>(allDirs.size());
    List<List<Integer>> dItAdj = new ArrayList<>(allDirs.size());
    List<List<Integer>> dTtAdj = new ArrayList<>(allDirs.size());
    idx = 0;
    for (String d : allDirs) {
      dirSids[idx++] = internStr(strings, strMap, d);
      dLpAdj.add(new ArrayList<>(dirListPkgs.getOrDefault(d, new TreeSet<>())));
      dLtAdj.add(new ArrayList<>(dirListTgts.getOrDefault(d, new TreeSet<>())));
      dItAdj.add(new ArrayList<>(dirIncTgts.getOrDefault(d, new TreeSet<>())));
      dTtAdj.add(new ArrayList<>(dirTreeTgts.getOrDefault(d, new TreeSet<>())));
    }

    int[] erSids = new int[extNew.size()];
    List<List<Integer>> erAdj = new ArrayList<>(extNew.size());
    idx = 0;
    for (Map.Entry<String, TreeSet<Integer>> e : extNew.entrySet()) {
      erSids[idx++] = internStr(strings, strMap, e.getKey());
      erAdj.add(new ArrayList<>(e.getValue()));
    }

    UnsyncByteWriter payload = new UnsyncByteWriter(256 * 1024);
    payload.writeU64(createdAtSecs);
    payload.writeLpStr(baselineSha);
    payload.writeLpStr(flagsHash);

    payload.writeU32(strings.size());
    for (String s : strings) {
      payload.writeLpStr(s);
    }
    payload.writeU32Array(pkgSids);

    payload.writeU32(numNew);
    for (int i = 0; i < numNew; i++) {
      TargetRecord t = targets.get(i);
      payload.writeU32(tgtLblSids[i]);
      payload.writeU32(t.pkgId);
      payload.writeU32(tgtRcSids[i]);
      payload.writeU32(t.flags);
    }
    payload.writeCsr(tgtTagSids);
    payload.writeCsr(suiteAdj);
    payload.writeCsr(targetRdepsAdj);
    payload.writeCsr(prunedRdepsAdj);

    payload.writeU32Array(fileSids);
    payload.writeCsrBitSets(fileAdjBits);

    payload.writeU32Array(pFileSids);
    payload.writeCsrBitSets(pFileAdjBits);

    payload.writeU32Array(fdSids);
    payload.writeCsr(fdPkgAdj);
    payload.writeCsr(fdTgtAdj);

    payload.writeU32Array(dirSids);
    payload.writeCsr(dLpAdj);
    payload.writeCsr(dLtAdj);
    payload.writeCsr(dItAdj);
    payload.writeCsr(dTtAdj);

    payload.writeU32Array(erSids);
    payload.writeCsr(erAdj);

    int bodyLen = payload.size();
    byte[] out = new byte[16 + bodyLen];
    System.arraycopy(TGR1_MAGIC, 0, out, 0, 4);
    putU32Le(out, 4, TGR1_VERSION);
    putU32Le(out, 8, featureFlags);
    System.arraycopy(payload.backingArray(), 0, out, 16, bodyLen);

    CRC32 crc = new CRC32();
    crc.update(out, 0, 12);
    crc.update(out, 16, bodyLen);
    putU32Le(out, 12, (int) crc.getValue());
    return out;
  }

  private static void putU32Le(byte[] dst, int off, int v) {
    dst[off] = (byte) v;
    dst[off + 1] = (byte) (v >>> 8);
    dst[off + 2] = (byte) (v >>> 16);
    dst[off + 3] = (byte) (v >>> 24);
  }

  /** Fast unsynchronized little-endian byte writer (avoids millions of synchronized BAOS writes). */
  private static final class UnsyncByteWriter {
    private byte[] buf;
    private int pos;

    UnsyncByteWriter(int initialCapacity) {
      this.buf = new byte[initialCapacity];
    }

    int size() {
      return pos;
    }

    byte[] backingArray() {
      return buf;
    }

    private void ensure(int extra) {
      int needed = pos + extra;
      if (needed > buf.length) {
        int next = Math.max(needed, buf.length << 1);
        buf = Arrays.copyOf(buf, next);
      }
    }

    void writeU32(int v) {
      ensure(4);
      buf[pos] = (byte) v;
      buf[pos + 1] = (byte) (v >>> 8);
      buf[pos + 2] = (byte) (v >>> 16);
      buf[pos + 3] = (byte) (v >>> 24);
      pos += 4;
    }

    void writeU64(long v) {
      writeU32((int) v);
      writeU32((int) (v >>> 32));
    }

    void writeLpStr(String s) {
      byte[] b = s.getBytes(UTF_8);
      ensure(4 + b.length);
      putU32Le(buf, pos, b.length);
      pos += 4;
      System.arraycopy(b, 0, buf, pos, b.length);
      pos += b.length;
    }

    void writeU32Array(int[] arr) {
      ensure(4 + arr.length * 4);
      putU32Le(buf, pos, arr.length);
      pos += 4;
      for (int v : arr) {
        putU32Le(buf, pos, v);
        pos += 4;
      }
    }

    void writeCsr(List<List<Integer>> adj) {
      int n = adj.size();
      int total = 0;
      ensure((n + 3) * 4);
      putU32Le(buf, pos, n + 1);
      pos += 4;
      for (List<Integer> row : adj) {
        putU32Le(buf, pos, total);
        pos += 4;
        total += row.size();
      }
      putU32Le(buf, pos, total);
      pos += 4;
      putU32Le(buf, pos, total);
      pos += 4;
      ensure(total * 4);
      for (List<Integer> row : adj) {
        for (int i = 0, sz = row.size(); i < sz; i++) {
          putU32Le(buf, pos, row.get(i));
          pos += 4;
        }
      }
    }

    void writeCsrBitSets(List<BitSet> adj) {
      int n = adj.size();
      int total = 0;
      ensure((n + 3) * 4);
      putU32Le(buf, pos, n + 1);
      pos += 4;
      for (BitSet row : adj) {
        putU32Le(buf, pos, total);
        pos += 4;
        total += row.cardinality();
      }
      putU32Le(buf, pos, total);
      pos += 4;
      putU32Le(buf, pos, total);
      pos += 4;
      ensure(total * 4);
      for (BitSet row : adj) {
        for (int v = row.nextSetBit(0); v >= 0; v = row.nextSetBit(v + 1)) {
          putU32Le(buf, pos, v);
          pos += 4;
        }
      }
    }
  }

  private static String stripTrailingSlashes(String s) {
    int end = s.length();
    while (end > 0 && s.charAt(end - 1) == '/') {
      end--;
    }
    return s.substring(0, end);
  }

  private static int internStr(List<String> strings, Map<String, Integer> map, String s) {
    Integer existing = map.get(s);
    if (existing != null) {
      return existing;
    }
    int id = strings.size();
    strings.add(s);
    map.put(s, id);
    return id;
  }

  private static void writeU32(ByteArrayOutputStream out, int v) {
    out.write(v & 0xFF);
    out.write((v >>> 8) & 0xFF);
    out.write((v >>> 16) & 0xFF);
    out.write((v >>> 24) & 0xFF);
  }

  private static void writeU64(ByteArrayOutputStream out, long v) {
    writeU32(out, (int) v);
    writeU32(out, (int) (v >>> 32));
  }

  private static void writeLpStr(ByteArrayOutputStream out, String s) {
    byte[] b = s.getBytes(UTF_8);
    writeU32(out, b.length);
    out.write(b, 0, b.length);
  }

  private static void writeU32Array(ByteArrayOutputStream out, int[] arr) {
    writeU32(out, arr.length);
    for (int v : arr) {
      writeU32(out, v);
    }
  }

  private static List<Integer> bitSetToSortedList(@Nullable BitSet bs) {
    if (bs == null || bs.isEmpty()) {
      return Collections.emptyList();
    }
    List<Integer> out = new ArrayList<>(bs.cardinality());
    for (int i = bs.nextSetBit(0); i >= 0; i = bs.nextSetBit(i + 1)) {
      out.add(i);
    }
    return out;
  }

  private static void writeCsrBitSets(ByteArrayOutputStream out, List<BitSet> adj) {
    int n = adj.size();
    int total = 0;
    writeU32(out, n + 1);
    for (BitSet row : adj) {
      writeU32(out, total);
      total += row.cardinality();
    }
    writeU32(out, total);
    writeU32(out, total);
    for (BitSet row : adj) {
      for (int v = row.nextSetBit(0); v >= 0; v = row.nextSetBit(v + 1)) {
        writeU32(out, v);
      }
    }
  }

  private static void writeCsr(ByteArrayOutputStream out, List<List<Integer>> adj) {
    int n = adj.size();
    int total = 0;
    writeU32(out, n + 1);
    for (List<Integer> row : adj) {
      writeU32(out, total);
      total += row.size();
    }
    writeU32(out, total);
    writeU32(out, total);
    for (List<Integer> row : adj) {
      for (int v : row) {
        writeU32(out, v);
      }
    }
  }

  private static void writeCsrDedup(ByteArrayOutputStream out, List<List<Integer>> adj) {
    List<List<Integer>> deduped = new ArrayList<>(adj.size());
    for (List<Integer> row : adj) {
      if (row.size() <= 1) {
        deduped.add(row);
      } else {
        List<Integer> copy = new ArrayList<>(row);
        copy.sort(Comparator.naturalOrder());
        List<Integer> uniq = new ArrayList<>(copy.size());
        int prev = Integer.MIN_VALUE;
        for (int v : copy) {
          if (uniq.isEmpty() || v != prev) {
            uniq.add(v);
            prev = v;
          }
        }
        deduped.add(uniq);
      }
    }
    writeCsr(out, deduped);
  }

  private static boolean isBuildFile(String p) {
    int slash = p.lastIndexOf('/');
    String base = slash >= 0 ? p.substring(slash + 1) : p;
    return base.equals("BUILD") || base.equals("BUILD.bazel");
  }

  private static boolean isBuildOrBzl(String p) {
    return p.endsWith(".bzl") || isBuildFile(p);
  }

  /**
   * Returns the deepest known Bazel package that owns directory {@code dir} (longest prefix match
   * respecting Bazel subpackage boundaries), or {@code -1} if none exists.
   */
  private static int findOwnerPkgId(String dir, Map<String, Integer> pkgToId) {
    String cur = dir;
    while (true) {
      Integer pid = pkgToId.get(cur);
      if (pid != null) {
        return pid;
      }
      if (cur.isEmpty()) {
        return -1;
      }
      cur = parentDir(cur);
    }
  }

  /**
   * Reusable primitive-array cycle-safe transitive seed reducer (zero per-call visited/queue
   * allocations, zero Integer boxing during BFS).
   */
  private static final class SeedReducer {
    private final int numTargets;
    private final int[][] pkgTargets;
    private final int[][] rdepsAdj;
    private final int[] rdepsInDeg;
    private final int[] visitedStamp;
    private final int[] queue;
    private int stamp = 0;

    SeedReducer(int numTargets, int[][] pkgTargets, int[][] rdepsAdj, int[] rdepsInDeg) {
      this.numTargets = numTargets;
      this.pkgTargets = pkgTargets;
      this.rdepsAdj = rdepsAdj;
      this.rdepsInDeg = rdepsInDeg;
      this.visitedStamp = new int[numTargets];
      this.queue = new int[Math.max(1, numTargets)];
    }

    TreeSet<Integer> reduce(TreeSet<Integer> seeds, Set<Integer> coveredPkgs) {
      if (seeds.isEmpty()) {
        return new TreeSet<>();
      }
      int curStamp = ++stamp;
      int head = 0;
      int tail = 0;
      for (int pid : coveredPkgs) {
        for (int tid : pkgTargets[pid]) {
          if (visitedStamp[tid] != curStamp) {
            visitedStamp[tid] = curStamp;
            queue[tail++] = tid;
          }
        }
      }
      while (head < tail) {
        int u = queue[head++];
        for (int v : rdepsAdj[u]) {
          if (visitedStamp[v] != curStamp) {
            visitedStamp[v] = curStamp;
            queue[tail++] = v;
          }
        }
      }
      List<Integer> ordered = new ArrayList<>();
      for (int u : seeds) {
        if (u >= 0 && u < numTargets && visitedStamp[u] != curStamp) {
          ordered.add(u);
        }
      }
      ordered.sort(
          (a, b) -> {
            int cmp = Integer.compare(rdepsInDeg[a], rdepsInDeg[b]);
            return cmp != 0 ? cmp : Integer.compare(a, b);
          });
      TreeSet<Integer> reduced = new TreeSet<>();
      for (int u : ordered) {
        if (visitedStamp[u] == curStamp) {
          continue;
        }
        reduced.add(u);
        visitedStamp[u] = curStamp;
        head = 0;
        tail = 0;
        queue[tail++] = u;
        while (head < tail) {
          int cur = queue[head++];
          for (int v : rdepsAdj[cur]) {
            if (visitedStamp[v] != curStamp) {
              visitedStamp[v] = curStamp;
              queue[tail++] = v;
            }
          }
        }
      }
      return reduced;
    }
  }

  @Nullable
  private static String parentDir(String p) {
    int slash = p.lastIndexOf('/');
    return slash >= 0 ? p.substring(0, slash) : "";
  }

  private static boolean isHeaderPath(String p) {
    return p.endsWith(".h")
        || p.endsWith(".hh")
        || p.endsWith(".hpp")
        || p.endsWith(".hxx")
        || p.endsWith(".H")
        || p.endsWith(".hp")
        || p.endsWith(".inc")
        || p.endsWith(".inl")
        || p.endsWith(".ipp")
        || p.endsWith(".tpp")
        || p.endsWith(".txx")
        || p.endsWith(".def");
  }

  @Nullable
  private static String externalRepoFromExecPath(String p) {
    String rest = null;
    if (p.startsWith("external/")) {
      rest = p.substring("external/".length());
    } else if (p.startsWith("../")) {
      rest = p.substring(3);
    } else if (p.startsWith("bazel-out/")) {
      int idx = p.indexOf("/external/");
      if (idx >= 0) {
        rest = p.substring(idx + "/external/".length());
      }
    }
    if (rest == null || rest.isEmpty()) {
      return null;
    }
    int slash = rest.indexOf('/');
    return slash > 0 ? rest.substring(0, slash) : rest;
  }

  private static String normalizeMainLabel(Label label) {
    String lbl = label.getCanonicalForm();
    if (lbl.startsWith("@@//")) {
      return lbl.substring(2);
    }
    if (lbl.startsWith("@//")) {
      return lbl.substring(1);
    }
    return lbl;
  }

  private static String escapeJson(String s) {
    return s.replace("\\", "\\\\").replace("\"", "\\\"");
  }
}
