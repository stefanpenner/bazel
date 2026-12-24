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
package com.google.devtools.build.lib.skyframe;

import com.google.common.collect.ImmutableMap;
import com.google.devtools.build.lib.actions.Artifact;
import com.google.devtools.build.lib.actions.Artifact.TreeFileArtifact;
import com.google.devtools.build.lib.actions.FileArtifactValue;
import com.google.devtools.build.lib.actions.FileStateType;
import com.google.devtools.build.lib.actions.OutputChecker;
import com.google.devtools.build.lib.actions.RichArtifactData;
import com.google.devtools.build.lib.actions.RunfilesArtifactValue;
import com.google.devtools.build.lib.vfs.DigestUtils;
import com.google.devtools.build.lib.vfs.Dirent;
import com.google.devtools.build.lib.vfs.PathFragment;
import com.google.devtools.build.lib.vfs.XattrProvider;
import com.google.devtools.build.skyframe.SkyKey;
import com.google.devtools.build.skyframe.SkyValue;
import java.io.FileNotFoundException;
import java.io.IOException;
import java.util.Arrays;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

/**
 * Checks that the outputs a cached execution value describes are the ones on disk.
 *
 * <p>A cached value replaces the execution of an action. The action is what writes its outputs, so
 * without this check a cached value can stand for a file that is absent, or that an earlier build
 * wrote.
 */
final class CachedOutputValidator {
  private final XattrProvider xattrProvider;
  private final OutputChecker outputChecker;
  private final boolean fetchesRemoteOutputs;

  /**
   * @param fetchesRemoteOutputs whether the build fetches the remote outputs that it needs on disk
   */
  CachedOutputValidator(
      XattrProvider xattrProvider, OutputChecker outputChecker, boolean fetchesRemoteOutputs) {
    this.xattrProvider = xattrProvider;
    this.outputChecker = outputChecker;
    this.fetchesRemoteOutputs = fetchesRemoteOutputs;
  }

  /** Returns whether every output in {@code value}, the cached value of {@code key}, is on disk. */
  boolean matchesDisk(SkyKey key, SkyValue value) throws InterruptedException {
    return switch (value) {
      case ActionExecutionValue actionValue ->
          filesMatch(actionValue.getAllFileValues())
              && treesMatch(actionValue.getAllTreeArtifactValues())
              && richDataMatches(actionValue.getRichArtifactData());
      case TreeArtifactValue tree -> treeMatches((Artifact) key, tree);
      default -> throw new IllegalStateException("no output check for " + value.getClass());
    };
  }

  private boolean filesMatch(Map<? extends Artifact, FileArtifactValue> files) {
    for (var file : files.entrySet()) {
      if (!fileMatches(file.getKey(), file.getValue())) {
        return false;
      }
    }
    return true;
  }

  private boolean treesMatch(Map<Artifact, TreeArtifactValue> trees) throws InterruptedException {
    for (var tree : trees.entrySet()) {
      if (!treeMatches(tree.getKey(), tree.getValue())) {
        return false;
      }
    }
    return true;
  }

  /**
   * A runfiles tree is a set of links. Its cached value also stands for the files the links point
   * to, because nothing else in the build requests them.
   */
  private boolean richDataMatches(RichArtifactData data) throws InterruptedException {
    if (data == null) {
      return true;
    }
    if (!(data instanceof RunfilesArtifactValue runfiles)) {
      return false;
    }
    var files = ImmutableMap.<Artifact, FileArtifactValue>builder();
    var trees = ImmutableMap.<Artifact, TreeArtifactValue>builder();
    runfiles.forEachFile(files::put);
    runfiles.forEachTree(trees::put);
    return filesMatch(files.buildKeepingLast()) && treesMatch(trees.buildKeepingLast());
  }

  private boolean fileMatches(Artifact file, FileArtifactValue expected) {
    if (file.isRunfilesTree()) {
      return true;
    }
    try {
      if (file.isSourceArtifact()) {
        // The cache key covers the content of a source file. An external repository can still be
        // absent from this output base.
        return file.getPath().exists();
      }
      FileArtifactValue actual =
          ActionOutputMetadataStore.fileArtifactValueFromArtifact(
              file, /* statNoFollow= */ null, xattrProvider, /* tsgm= */ null);
      if (actual.getType() == FileStateType.NONEXISTENT) {
        return canBeAbsent(file, expected);
      }
      return contentMatches(file, expected, actual);
    } catch (FileNotFoundException e) {
      return canBeAbsent(file, expected);
    } catch (IOException e) {
      return false;
    }
  }

  private boolean canBeAbsent(Artifact file, FileArtifactValue expected) {
    return expected.isInMemoryOutput()
        || (expected.isRemote()
            && (fetchesRemoteOutputs || outputChecker.shouldTrustMetadata(file, expected)));
  }

  private static boolean contentMatches(
      Artifact file, FileArtifactValue expected, FileArtifactValue actual) throws IOException {
    if (expected.getType() != actual.getType()) {
      return false;
    }
    if (expected.getType() == FileStateType.DIRECTORY) {
      return true;
    }
    if (expected.getType() == FileStateType.REGULAR_FILE
        && expected.getSize() != actual.getSize()) {
      return false;
    }
    byte[] actualDigest = actual.getDigest();
    if (actualDigest == null) {
      actualDigest = DigestUtils.manuallyComputeDigest(file.getPath(), /* status= */ null);
    }
    return Arrays.equals(expected.getDigest(), actualDigest);
  }

  private boolean treeMatches(Artifact tree, TreeArtifactValue expected)
      throws InterruptedException {
    var archived = expected.getArchivedRepresentation();
    if (archived.isPresent()
        && !fileMatches(
            archived.get().archivedTreeFileArtifact(), archived.get().archivedFileValue())) {
      return false;
    }

    Map<TreeFileArtifact, FileArtifactValue> children = expected.getChildValues();
    if (!filesMatch(children)) {
      return false;
    }

    Set<PathFragment> extraFiles = ConcurrentHashMap.newKeySet();
    try {
      if (!children.isEmpty() && !tree.getPath().exists()) {
        // Every child is remote, or the check above fails.
        return true;
      }
      TreeArtifactValue.visitTree(
          tree.getPath(),
          (path, type, traversedSymlink) -> {
            if (type != Dirent.Type.DIRECTORY) {
              extraFiles.add(path);
            }
          });
    } catch (IOException e) {
      return false;
    }
    for (TreeFileArtifact child : children.keySet()) {
      extraFiles.remove(child.getParentRelativePath());
    }
    return extraFiles.isEmpty();
  }
}
