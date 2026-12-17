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

  private static final byte[] SKR1_MAGIC = new byte[] {'S', 'K', 'R', '1'};
  private static final int SKR1_VERSION = 1;
  private static final AtomicLong PUBLISH_SEQ = new AtomicLong(0);

  static final int FEAT_FILE_DEPS = 1 << 0;
  static final int FEAT_LISTING_DEPS = 1 << 1;
  static final int FEAT_DECLARED_OVERLAY = 1 << 2;
  static final int FEAT_INCLUDE_ROOTS = 1 << 3;
  static final int FEAT_TARGET_META = 1 << 4;

  static final int TARGET_IS_TEST = 1 << 0;
  static final int TARGET_IS_MANUAL = 1 << 1;
  static final int TARGET_IS_MQ_BARRIER = 1 << 2;
  static final int TARGET_IS_MQ_ALWAYS_VERIFY = 1 << 3;
  static final int TARGET_IS_MQ_IGNORE_AFFECTED = 1 << 4;
  static final int TARGET_IS_TEST_SUITE = 1 << 5;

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
   * Builds a complete {@code SKR1} v1 binary byte array directly from the in-memory Skyframe graph
   * and {@link FileOpNodeMemoizingLookup} during {@code SKY5} upload.
   */
  static byte[] buildSkr1Bytes(
      InMemoryGraph graph,
      ImmutableSet<SkyKey> selectedKeys,
      @Nullable FileOpNodeMemoizingLookup fileOpNodes,
      String baselineSha,
      String flagsHash)
      throws InterruptedException {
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
              RawAttributeMapper mapper = RawAttributeMapper.of(rule);
              if (mapper.has("tests", BuildType.LABEL_LIST)) {
                List<String> normMembers = new ArrayList<>();
                if (!mapper.isConfigurable("tests")) {
                  List<Label> memberLabels = mapper.get("tests", BuildType.LABEL_LIST);
                  if (memberLabels != null) {
                    for (Label ml : memberLabels) {
                      if (ml.getRepository().isMain()) {
                        normMembers.add(normalizeMainLabel(ml));
                      }
                    }
                  }
                } else {
                  // Safely expand configurable `tests = select(...)` without throwing.
                  mapper.visitLabels(
                      "tests",
                      ml -> {
                        if (ml != null && ml.getRepository().isMain()) {
                          normMembers.add(normalizeMainLabel(ml));
                        }
                      });
                }
                if (!normMembers.isEmpty()) {
                  suiteDirectMembers.put(lbl, normMembers);
                }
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
    // so `--include-suite //rbe:verify_matrix` and nested suites are always indexed!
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
          RawAttributeMapper mapper = RawAttributeMapper.of(rule);
          if (mapper.has("tests", BuildType.LABEL_LIST)) {
            List<String> normMembers = new ArrayList<>();
            if (!mapper.isConfigurable("tests")) {
              List<Label> memberLabels = mapper.get("tests", BuildType.LABEL_LIST);
              if (memberLabels != null) {
                for (Label ml : memberLabels) {
                  if (ml.getRepository().isMain()) {
                    normMembers.add(normalizeMainLabel(ml));
                  }
                }
              }
            } else {
              mapper.visitLabels(
                  "tests",
                  ml -> {
                    if (ml != null && ml.getRepository().isMain()) {
                      normMembers.add(normalizeMainLabel(ml));
                    }
                  });
            }
            if (!normMembers.isEmpty()) {
              suiteDirectMembers.put(suiteLbl, normMembers);
            }
          }
        }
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
      // For zero-action rules (e.g. `filegroup` like `//:mq_barrier_inputs`) and `build_test`
      // rules (whose trivial script action has empty inputs and relies on DefaultInfo.files),
      // attach a virtual `FilesToBuild` action over FileProvider.getFilesToBuild().
      if (!anyAction || targets.get(tid).ruleClass.contains("build_test")) {
        for (RuleConfiguredTargetValue rctv : e.getValue()) {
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
    TreeMap<String, TreeSet<Integer>> fileDepPkgs = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> fileDepTargets = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> listingDirPkgs = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> listingDirTargets = new TreeMap<>();
    TreeMap<String, TreeSet<Integer>> extRepoFileOpTargets = new TreeMap<>();
    boolean hasFileOps = false;
    boolean fileOpsComplete = (fileOpNodes != null);

    if (fileOpNodes != null) {
      IdentityHashMap<FileOpNode, Integer> opToId = new IdentityHashMap<>(16384);
      List<List<Integer>> opToParents = new ArrayList<>(16384);
      List<List<Integer>> opToDirectTids = new ArrayList<>(16384);
      TreeMap<String, List<Integer>> buildBzlLeafOps = new TreeMap<>();
      TreeMap<String, List<Integer>> listingLeafOps = new TreeMap<>();
      TreeMap<String, List<Integer>> extRepoLeafOps = new TreeMap<>();
      ArrayDeque<FileOpNode> stack = new ArrayDeque<>(4096);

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
          int rootId = internFileOpNode(rootOp, opToId, opToParents, opToDirectTids, stack);
          opToDirectTids.get(rootId).add(tid);
        }
      }

      // Walk the FileOpNode DAG once iteratively to build reverse edges + leaf seeds.
      while (!stack.isEmpty()) {
        FileOpNode cur = stack.pop();
        int curId = opToId.get(cur);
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
          for (int i = 0; i < cnt; i++) {
            FileOpNode child = nested.getAnalysisDependency(i);
            int childId = internFileOpNode(child, opToId, opToParents, opToDirectTids, stack);
            opToParents.get(childId).add(curId);
          }
        } else {
          // Unknown/remote FileOpNode (e.g. hybrid download+upload RemoteFileOpNode) -> incomplete!
          fileOpsComplete = false;
        }
      }

      int totalOps = opToParents.size();
      int[] visitedStamp = new int[totalOps];
      int stamp = 0;
      ArrayDeque<Integer> bfsQ = new ArrayDeque<>(1024);

      for (Map.Entry<String, List<Integer>> e : buildBzlLeafOps.entrySet()) {
        stamp++;
        TreeSet<Integer> hitTids =
            reverseBfsFileOps(e.getValue(), opToParents, opToDirectTids, visitedStamp, stamp, bfsQ);
        if (!hitTids.isEmpty()) {
          TreeSet<Integer> hitPkgs = fileDepPkgs.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          TreeSet<Integer> hitTgtSet =
              fileDepTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          for (int tid : hitTids) {
            hitPkgs.add(targets.get(tid).pkgId);
            hitTgtSet.add(tid);
          }
        }
      }

      for (Map.Entry<String, List<Integer>> e : listingLeafOps.entrySet()) {
        stamp++;
        TreeSet<Integer> hitTids =
            reverseBfsFileOps(e.getValue(), opToParents, opToDirectTids, visitedStamp, stamp, bfsQ);
        if (!hitTids.isEmpty()) {
          TreeSet<Integer> hitPkgs =
              listingDirPkgs.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          TreeSet<Integer> hitTgtSet =
              listingDirTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>());
          for (int tid : hitTids) {
            hitPkgs.add(targets.get(tid).pkgId);
            hitTgtSet.add(tid);
          }
        }
      }

      for (Map.Entry<String, List<Integer>> e : extRepoLeafOps.entrySet()) {
        stamp++;
        TreeSet<Integer> hitTids =
            reverseBfsFileOps(e.getValue(), opToParents, opToDirectTids, visitedStamp, stamp, bfsQ);
        if (!hitTids.isEmpty()) {
          extRepoFileOpTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>()).addAll(hitTids);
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

    TreeMap<String, TreeSet<Integer>> extRepoTargets = new TreeMap<>();
    for (Map.Entry<String, List<Integer>> e : extRepoArtSeeds.entrySet()) {
      TreeSet<Integer> hitTids =
          bfsTargets(
              e.getValue(),
              artToDsAdj,
              dsToParentsAdj,
              dsToActionsAdj,
              declaredDsToActionsAdj,
              actions);
      if (!hitTids.isEmpty()) {
        extRepoTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>()).addAll(hitTids);
      }
    }
    for (Map.Entry<String, TreeSet<Integer>> e : extRepoFileOpTargets.entrySet()) {
      extRepoTargets.computeIfAbsent(e.getKey(), k -> new TreeSet<>()).addAll(e.getValue());
    }

    TreeMap<String, TreeSet<Integer>> includeRootTargets = new TreeMap<>();
    for (Map.Entry<String, List<Integer>> e : incRootArtSeeds.entrySet()) {
      Set<Integer> hitActs =
          bfsActions(
              e.getValue(),
              artToDsAdj,
              dsToParentsAdj,
              dsToActionsAdj,
              declaredDsToActionsAdj,
              actions);
      TreeSet<Integer> tids = new TreeSet<>();
      for (int aid : hitActs) {
        if (actions.get(aid).discoversInputs) {
          tids.add(actions.get(aid).targetId);
        }
      }
      if (!tids.isEmpty()) {
        includeRootTargets.put(e.getKey(), tids);
      }
    }

    // 5. Losslessly compact non-output `external/` leaf artifacts and clear `bazel-out/` path
    //    strings (matching Rust `compact_external_leaves_and_derived_paths`): Layer 4
    //    `extRepoTargets` and `includeRootTargets` are already materialized above, and non-output
    //    `external/` leaves have in-degree 0 and can never be seeded by a main-repo Git diff.
    CompactedArtifacts compacted =
        compactExternalLeavesAndDerivedPaths(artPaths, artIsTree, artToDsAdj, actions);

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

    return encodeSkr1(
        featureFlags,
        Instant.now().getEpochSecond(),
        baselineSha,
        flagsHash,
        packages,
        targets,
        compacted.artPaths,
        compacted.artIsTree,
        depSetCount,
        compacted.artToDsAdj,
        dsToParentsAdj,
        dsToActionsAdj,
        declaredDsToActionsAdj,
        compacted.actions,
        fileDepPkgs,
        fileDepTargets,
        listingDirPkgs,
        listingDirTargets,
        extRepoTargets,
        includeRootTargets);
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
                + "  \"format\": \"SKR1\",\n"
                + "  \"version\": %d,\n"
                + "  \"manifest_id\": \"%s\",\n"
                + "  \"baseline_sha\": \"%s\",\n"
                + "  \"flags_hash\": \"%s\",\n"
                + "  \"rdeps_file\": \"rdeps.skr1\",\n"
                + "  \"rdeps_bytes\": %d\n"
                + "}\n",
            SKR1_VERSION,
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

  private static int internFileOpNode(
      FileOpNode node,
      IdentityHashMap<FileOpNode, Integer> opToId,
      List<List<Integer>> opToParents,
      List<List<Integer>> opToDirectTids,
      ArrayDeque<FileOpNode> stack) {
    Integer existing = opToId.get(node);
    if (existing != null) {
      return existing;
    }
    int id = opToParents.size();
    opToId.put(node, id);
    opToParents.add(new ArrayList<>(2));
    opToDirectTids.add(new ArrayList<>(0));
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

  private static Set<Integer> bfsActions(
      List<Integer> seedArts,
      List<List<Integer>> artToDs,
      List<List<Integer>> dsToParents,
      List<List<Integer>> dsToActions,
      List<List<Integer>> declaredDsToActions,
      List<ActionRecord> actions) {
    Set<Integer> seenArt = new HashSet<>();
    Set<Integer> seenDs = new HashSet<>();
    Set<Integer> seenAct = new HashSet<>();
    ArrayDeque<Integer> artQ = new ArrayDeque<>();
    ArrayDeque<Integer> dsQ = new ArrayDeque<>();
    for (int a : seedArts) {
      if (seenArt.add(a)) {
        artQ.add(a);
      }
    }
    while (true) {
      while (!artQ.isEmpty()) {
        int a = artQ.poll();
        for (int ds : artToDs.get(a)) {
          if (seenDs.add(ds)) {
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
          if (seenDs.add(p)) {
            dsQ.add(p);
          }
        }
        for (int actId : dsToActions.get(ds)) {
          if (seenAct.add(actId)) {
            for (int out : actions.get(actId).outputs) {
              if (seenArt.add(out)) {
                artQ.add(out);
              }
            }
          }
        }
        for (int actId : declaredDsToActions.get(ds)) {
          if (seenAct.add(actId)) {
            for (int out : actions.get(actId).outputs) {
              if (seenArt.add(out)) {
                artQ.add(out);
              }
            }
          }
        }
      }
    }
    return seenAct;
  }

  private static TreeSet<Integer> bfsTargets(
      List<Integer> seedArts,
      List<List<Integer>> artToDs,
      List<List<Integer>> dsToParents,
      List<List<Integer>> dsToActions,
      List<List<Integer>> declaredDsToActions,
      List<ActionRecord> actions) {
    Set<Integer> hitActs =
        bfsActions(seedArts, artToDs, dsToParents, dsToActions, declaredDsToActions, actions);
    TreeSet<Integer> tids = new TreeSet<>();
    for (int aid : hitActs) {
      tids.add(actions.get(aid).targetId);
    }
    return tids;
  }

  /** Encodes the exact SKR1 v1 binary payload (matches `bazel-delta/src/skr1.rs`). */
  static byte[] encodeSkr1(
      int featureFlags,
      long createdAtSecs,
      String baselineSha,
      String flagsHash,
      List<String> packages,
      List<TargetRecord> targets,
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
      TreeMap<String, TreeSet<Integer>> extRepoTargets,
      TreeMap<String, TreeSet<Integer>> includeRootTargets) {
    List<String> strings = new ArrayList<>();
    Map<String, Integer> strMap = new HashMap<>();

    int[] pkgSids = new int[packages.size()];
    for (int i = 0; i < packages.size(); i++) {
      pkgSids[i] = internStr(strings, strMap, packages.get(i));
    }

    int[] tgtLblSids = new int[targets.size()];
    int[] tgtRcSids = new int[targets.size()];
    List<List<Integer>> tgtTagSids = new ArrayList<>(targets.size());
    for (int i = 0; i < targets.size(); i++) {
      TargetRecord t = targets.get(i);
      tgtLblSids[i] = internStr(strings, strMap, t.label);
      tgtRcSids[i] = internStr(strings, strMap, t.ruleClass);
      List<Integer> ts = new ArrayList<>(t.tags.size());
      for (String tag : t.tags) {
        ts.add(internStr(strings, strMap, tag));
      }
      tgtTagSids.add(ts);
    }

    int[] artSids = new int[artPaths.size()];
    for (int i = 0; i < artPaths.size(); i++) {
      artSids[i] = internStr(strings, strMap, artPaths.get(i));
    }

    int[] actMnemSids = new int[actions.size()];
    List<List<Integer>> actOutAdj = new ArrayList<>(actions.size());
    for (int i = 0; i < actions.size(); i++) {
      ActionRecord a = actions.get(i);
      actMnemSids[i] = internStr(strings, strMap, a.mnemonic);
      List<Integer> outs = new ArrayList<>(a.outputs.length);
      for (int o : a.outputs) {
        outs.add(o);
      }
      actOutAdj.add(outs);
    }

    int[] fdSids = new int[fileDepPkgs.size()];
    List<List<Integer>> fdPkgAdj = new ArrayList<>(fileDepPkgs.size());
    List<List<Integer>> fdTgtAdj = new ArrayList<>(fileDepPkgs.size());
    int fi = 0;
    for (Map.Entry<String, TreeSet<Integer>> e : fileDepPkgs.entrySet()) {
      fdSids[fi++] = internStr(strings, strMap, e.getKey());
      fdPkgAdj.add(new ArrayList<>(e.getValue()));
      fdTgtAdj.add(new ArrayList<>(fileDepTargets.getOrDefault(e.getKey(), new TreeSet<>())));
    }

    int[] ldSids = new int[listingDirPkgs.size()];
    List<List<Integer>> ldPkgAdj = new ArrayList<>(listingDirPkgs.size());
    List<List<Integer>> ldTgtAdj = new ArrayList<>(listingDirPkgs.size());
    int li = 0;
    for (Map.Entry<String, TreeSet<Integer>> e : listingDirPkgs.entrySet()) {
      ldSids[li++] = internStr(strings, strMap, e.getKey());
      ldPkgAdj.add(new ArrayList<>(e.getValue()));
      ldTgtAdj.add(new ArrayList<>(listingDirTargets.getOrDefault(e.getKey(), new TreeSet<>())));
    }

    int[] erSids = new int[extRepoTargets.size()];
    List<List<Integer>> erAdj = new ArrayList<>(extRepoTargets.size());
    int ei = 0;
    for (Map.Entry<String, TreeSet<Integer>> e : extRepoTargets.entrySet()) {
      erSids[ei++] = internStr(strings, strMap, e.getKey());
      erAdj.add(new ArrayList<>(e.getValue()));
    }

    int[] irSids = new int[includeRootTargets.size()];
    List<List<Integer>> irAdj = new ArrayList<>(includeRootTargets.size());
    int ii = 0;
    for (Map.Entry<String, TreeSet<Integer>> e : includeRootTargets.entrySet()) {
      irSids[ii++] = internStr(strings, strMap, e.getKey());
      irAdj.add(new ArrayList<>(e.getValue()));
    }

    ByteArrayOutputStream payload = new ByteArrayOutputStream(64 * 1024);
    writeU64(payload, createdAtSecs);
    writeLpStr(payload, baselineSha);
    writeLpStr(payload, flagsHash);

    // 1. Strings
    writeU32(payload, strings.size());
    for (String s : strings) {
      writeLpStr(payload, s);
    }
    // 2. Packages
    writeU32Array(payload, pkgSids);
    // 3. Targets + tags CSR
    writeU32(payload, targets.size());
    for (int i = 0; i < targets.size(); i++) {
      TargetRecord t = targets.get(i);
      writeU32(payload, tgtLblSids[i]);
      writeU32(payload, t.pkgId);
      writeU32(payload, tgtRcSids[i]);
      writeU32(payload, t.flags);
    }
    writeCsr(payload, tgtTagSids);
    // 4. Artifacts
    writeU32(payload, artPaths.size());
    for (int i = 0; i < artPaths.size(); i++) {
      writeU32(payload, artSids[i]);
      payload.write(artIsTree.get(i) ? ART_IS_TREE : 0);
    }
    // 5. DepSet DAG CSRs
    writeU32(payload, depSetCount);
    writeCsrDedup(payload, artToDs);
    writeCsrDedup(payload, dsToParents);
    writeCsrDedup(payload, dsToActions);
    writeCsrDedup(payload, declaredDsToActions);
    // 6. Actions + outputs CSR
    writeU32(payload, actions.size());
    for (int i = 0; i < actions.size(); i++) {
      ActionRecord a = actions.get(i);
      writeU32(payload, a.targetId);
      writeU32(payload, actMnemSids[i]);
      byte af = 0;
      if (a.discoversInputs) {
        af |= ACT_DISCOVERS_INPUTS;
      }
      if (a.isNoCache) {
        af |= ACT_NO_CACHE;
      }
      payload.write(af);
    }
    writeCsr(payload, actOutAdj);
    // 7. FileDeps
    writeU32Array(payload, fdSids);
    writeCsr(payload, fdPkgAdj);
    writeCsr(payload, fdTgtAdj);
    // 8. ListingDeps
    writeU32Array(payload, ldSids);
    writeCsr(payload, ldPkgAdj);
    writeCsr(payload, ldTgtAdj);
    // 9. ExtRepos
    writeU32Array(payload, erSids);
    writeCsr(payload, erAdj);
    // 10. IncludeRoots
    writeU32Array(payload, irSids);
    writeCsr(payload, irAdj);

    byte[] body = payload.toByteArray();
    CRC32 crc = new CRC32();
    crc.update(body);
    int crcVal = (int) crc.getValue();

    ByteArrayOutputStream out = new ByteArrayOutputStream(16 + body.length);
    out.write(SKR1_MAGIC, 0, 4);
    writeU32(out, SKR1_VERSION);
    writeU32(out, featureFlags);
    writeU32(out, crcVal);
    out.write(body, 0, body.length);
    return out.toByteArray();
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

  private static boolean isBuildOrBzl(String p) {
    if (p.endsWith(".bzl")) {
      return true;
    }
    int slash = p.lastIndexOf('/');
    String base = slash >= 0 ? p.substring(slash + 1) : p;
    return base.equals("BUILD") || base.equals("BUILD.bazel");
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
