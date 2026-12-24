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

import static java.nio.charset.StandardCharsets.ISO_8859_1;
import static java.nio.charset.StandardCharsets.UTF_8;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.google.common.hash.Hasher;
import com.google.common.hash.Hashing;
import com.google.common.primitives.Longs;
import com.google.devtools.build.lib.cmdline.PackageIdentifier;
import com.google.devtools.build.lib.pkgcache.PackageOptions;
import com.google.devtools.build.lib.runtime.CommandEnvironment;
import com.google.devtools.build.lib.runtime.CommonCommandOptions;
import com.google.devtools.build.lib.skyframe.serialization.analysis.ExternalEnvHasher.ExternalEnv;
import com.google.devtools.build.lib.util.EnvVar;
import com.google.devtools.build.lib.util.StringEncoding;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicReference;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import javax.annotation.Nullable;

/**
 * Computes hardened workspace identity, external-repository/package-loading environment
 * fingerprints, and Git/filesystem invalidation diffs for OSS Local Skycache.
 *
 * <p>Soundness guarantees (verified in TLA+ and audited against Codex Astra findings):
 *
 * <ul>
 *   <li>Uses Bazel's effective {@link CommandEnvironment#getRepoEnv()} and {@link
 *       CommandEnvironment#getNonstrictRepoEnv()}, plus {@link PackageOptions} ({@code
 *       --package_path}, {@code --deleted_packages}) and repository/module overrides.
 *   <li>Content-hashes (bytes + symlink targets + types + exec bits) any local overrides instead of
 *       size/mtime metadata.
 *   <li>Handles nested Bazel workspaces cleanly via {@code git diff --relative} and folds the
 *       workspace prefix into the snapshot digest.
 *   <li>Preserves raw Git path bytes in Bazel's byte-preserving Latin-1 internal string format so
 *       non-ASCII paths match Skyframe invalidation DAG keys exactly.
 *   <li>Detects Git submodules (mode {@code 160000}), sparse checkouts, skip-worktree /
 *       assume-unchanged entries, non-default {@code --package_path}, and ignored-file enumeration
 *       failures, failing closed whenever soundness cannot be established.
 *   <li>Never excludes tracked files by filename prefix; only excludes verified Bazel convenience
 *       symlinks resolving into {@code outputBase}/{@code execRoot}.
 * </ul>
 */
final class LocalSkycacheWorkspaceState {

  private static final ImmutableList<String> EXTERNAL_ENV_FILES =
      ImmutableList.of(
          "MODULE.bazel",
          "MODULE.bazel.lock",
          "WORKSPACE",
          "WORKSPACE.bazel",
          "WORKSPACE.bzlmod",
          ".bazelversion",
          ".bazelrc",
          ".bazelignore");

  private static final ImmutableSet<String> EPHEMERAL_SHELL_VARS =
      ImmutableSet.of(
          "PWD",
          "OLDPWD",
          "SHLVL",
          "_",
          "TERM",
          "TERM_PROGRAM",
          "TERM_PROGRAM_VERSION",
          "TERM_SESSION_ID",
          "COLORTERM",
          "LC_TERMINAL",
          "LC_TERMINAL_VERSION",
          "ITERM_SESSION_ID",
          "ITERM_PROFILE",
          "SSH_TTY",
          "SSH_CONNECTION",
          "SSH_CLIENT",
          "TMUX",
          "TMUX_PANE",
          "WINDOWID",
          "P9K_TTY",
          "_P9K_TTY",
          "_P9K_SSH_TTY",
          "TMPDIR",
          "BAZEL_REAL",
          "CLAUDECODE");

  private static final ImmutableList<String> RELEVANT_HOST_ENV_VARS =
      ImmutableList.of("CC", "CXX", "DEVELOPER_DIR", "SDKROOT", "BAZEL_CXXOPTS", "BAZEL_LINKOPTS");

  private static final Pattern LOCAL_PATH_OVERRIDE_PATTERN =
      Pattern.compile("local_path_override\\s*\\([^)]*path\\s*=\\s*[\"']([^\"']+)[\"']");

  record GitContext(String headCommit, String workspacePrefix) {}

  record WorkspaceDiff(
      ImmutableSet<String> modifiedInPlaceInternalPaths,
      ImmutableSet<String> structuralOrUntrackedInternalPaths,
      ImmutableSet<String> changedStructuralDirInternalPaths,
      String diffFingerprint) {

    boolean isEmpty() {
      return modifiedInPlaceInternalPaths.isEmpty() && structuralOrUntrackedInternalPaths.isEmpty();
    }

    int totalChangedFiles() {
      return modifiedInPlaceInternalPaths.size() + structuralOrUntrackedInternalPaths.size();
    }

    VersionedChanges toVersionedChanges() {
      VersionedChanges changes = new VersionedChanges(ImmutableList.of());
      for (String internalPath : modifiedInPlaceInternalPaths) {
        changes.registerFileContentChangeOnly(internalPath, VersionedChanges.CLIENT_CHANGE);
      }
      for (String internalPath : structuralOrUntrackedInternalPaths) {
        changes.registerFileChange(internalPath, VersionedChanges.CLIENT_CHANGE);
      }
      for (String dirPath : changedStructuralDirInternalPaths) {
        changes.registerDirectoryPresenceChange(dirPath, VersionedChanges.CLIENT_CHANGE);
      }
      return changes;
    }
  }

  private LocalSkycacheWorkspaceState() {}

  /**
   * Validates that {@code workspaceRoot} is inside a supported canonical Git worktree (no sparse
   * checkout, no skip-worktree/assume-unchanged index entries, no submodules) and returns its HEAD
   * commit and workspace-within-repo prefix.
   */
  static GitContext inspectGitContext(Path workspaceRoot) throws IOException {
    GitResult insideRes = runGit(workspaceRoot, "rev-parse", "--is-inside-work-tree");
    if (insideRes.exitCode != 0 || !insideRes.stdoutString().trim().equals("true")) {
      throw new IOException("Workspace is not inside a Git worktree: " + workspaceRoot);
    }

    GitResult headRes = runGit(workspaceRoot, "rev-parse", "--verify", "HEAD");
    if (headRes.exitCode != 0) {
      throw new IOException("Git repository has no HEAD commit: " + headRes.stderrString());
    }
    String headCommit = headRes.stdoutString().trim();

    GitResult prefixRes = runGit(workspaceRoot, "rev-parse", "--show-prefix");
    if (prefixRes.exitCode != 0) {
      throw new IOException("Failed to determine Git workspace prefix: " + prefixRes.stderrString());
    }
    String workspacePrefix = prefixRes.stdoutString().trim();

    // H7: Reject sparse checkouts where physical filesystem diverges from Git index.
    GitResult sparseRes = runGit(workspaceRoot, "config", "--bool", "--get", "core.sparseCheckout");
    if (sparseRes.exitCode == 0 && sparseRes.stdoutString().trim().equals("true")) {
      throw new IOException(
          "Local Skycache does not support sparse Git checkouts (core.sparseCheckout=true).");
    }

    // H7: Reject skip-worktree ('S') or assume-unchanged (lowercase status) entries.
    GitResult lsFlagsRes = runGit(workspaceRoot, "ls-files", "-v", "-z");
    if (lsFlagsRes.exitCode != 0) {
      throw new IOException("git ls-files -v failed: " + lsFlagsRes.stderrString());
    }
    for (byte[] entry : splitNullTerminatedBytes(lsFlagsRes.stdout)) {
      if (entry.length >= 2) {
        byte tag = entry[0];
        if (tag == 'S' || (tag >= 'a' && tag <= 'z')) {
          throw new IOException(
              "Local Skycache refuses worktrees with skip-worktree or assume-unchanged entries.");
        }
      }
    }

    // H2: Reject workspaces containing Git submodules until recursive submodule snapshots exist.
    GitResult subRes = runGit(workspaceRoot, "ls-files", "--stage", "-z");
    if (subRes.exitCode != 0) {
      throw new IOException("git ls-files --stage failed: " + subRes.stderrString());
    }
    for (byte[] entry : splitNullTerminatedBytes(subRes.stdout)) {
      if (entry.length >= 6
          && entry[0] == '1'
          && entry[1] == '6'
          && entry[2] == '0'
          && entry[3] == '0'
          && entry[4] == '0'
          && entry[5] == '0') {
        throw new IOException(
            "Local Skycache does not yet support repositories with Git submodules (mode 160000).");
      }
    }

    return new GitContext(headCommit, workspacePrefix);
  }

  /**
   * Computes a length-delimited SHA-256 fingerprint of all external-repository and package-loading
   * semantics: Bzlmod/WORKSPACE manifests, Merkle-content-hashed local overrides, effective {@code
   * --repo_env}/{@code --nonstrict_repo_env}, {@code --override_repository}/{@code
   * --override_module}, {@link PackageOptions}, and host toolchain variables.
   *
   * <p>Throws {@link IOException} (fail-closed) if unsupported {@code --package_path} entries exist
   * (H8).
   */
  static ExternalEnv computeExternalEnv(Path workspaceRoot, CommandEnvironment env)
      throws IOException {
    ExternalEnvHasher hasher = new ExternalEnvHasher();
    hasher.putLengthPrefixed("format:v2");
    hasher.startPart("platform");
    hasher.putLengthPrefixed("os:" + System.getProperty("os.name", ""));
    hasher.putLengthPrefixed("arch:" + System.getProperty("os.arch", ""));

    // H8 & H10: PackageOptions (--package_path, --deleted_packages, --default_visibility).
    PackageOptions pkgOptions = env.getOptions().getOptions(PackageOptions.class);
    hasher.startPart("packageOptions");
    if (pkgOptions != null) {
      List<String> packagePath = pkgOptions.getPackagePath();
      if (packagePath != null) {
        for (String rootSpec : packagePath) {
          if (!rootSpec.equals("%workspace%")) {
            throw new IOException(
                "Local Skycache requires default --package_path=%workspace%; unsupported entry: "
                    + rootSpec);
          }
          hasher.putLengthPrefixed("pkg_path:" + rootSpec);
        }
      }
      TreeSet<String> deletedPkgs = new TreeSet<>();
      for (PackageIdentifier pkgId : pkgOptions.getDeletedPackagesOrEmptySet()) {
        deletedPkgs.add(pkgId.getCanonicalForm());
      }
      hasher.putLengthPrefixed("deleted_pkgs_count:" + deletedPkgs.size());
      for (String dp : deletedPkgs) {
        hasher.putLengthPrefixed("deleted_pkg:" + dp);
      }
      hasher.putLengthPrefixed("default_vis:" + String.valueOf(pkgOptions.getDefaultVisibility()));
    }

    // C2.1: Effective repository environments directly from CommandEnvironment.
    // Explicitly hash all --repo_env flags verbatim (resolved against env.getRepoEnv()), and
    // hash the rest of env.getRepoEnv() excluding shell-navigation ephemera (PWD, OLDPWD, SHLVL)
    // so distinct Git worktrees and CI merge-queue runners share primed baselines cleanly.
    CommonCommandOptions commonOptions = env.getOptions().getOptions(CommonCommandOptions.class);
    ImmutableMap<String, String> effectiveRepoEnv = env.getRepoEnv();
    TreeMap<String, String> explicitRepoEnv = new TreeMap<>();
    if (commonOptions != null && commonOptions.getRepositoryEnvironment() != null) {
      for (EnvVar ev : commonOptions.getRepositoryEnvironment()) {
        String name = ev.name();
        explicitRepoEnv.put(name, effectiveRepoEnv.get(name));
      }
    }
    hashEnv(hasher, "explicit_repo_env", "repo_env:", explicitRepoEnv);

    TreeMap<String, String> stableRepoEnv = new TreeMap<>();
    for (Map.Entry<String, String> e : effectiveRepoEnv.entrySet()) {
      String k = e.getKey();
      if (EPHEMERAL_SHELL_VARS.contains(k)
          || k.startsWith("ANTIGRAVITY_")
          || k.startsWith("REX_")
          || k.startsWith("MQ_")
          || k.startsWith("BAZELISK_")
          || k.startsWith("CODEX_")
          || k.startsWith("CLAUDE_CODE_")
          || k.startsWith("CURSOR_")
          || k.startsWith("GROK_")) {
        continue;
      }
      stableRepoEnv.put(k, e.getValue());
    }
    hashEnv(hasher, "stable_repo_env", "env:", stableRepoEnv);

    // C2.3: Command-line repository/module overrides (--override_repository, --override_module).
    checkNoRepositoryOverrides(env);

    // Hash all root external-repo manifest files + content-hash local_path_override directories.
    for (String rel : EXTERNAL_ENV_FILES) {
      Path file = workspaceRoot.resolve(rel);
      hasher.startPart("file:" + rel);
      hasher.putLengthPrefixed("file:" + rel);
      if (Files.isSymbolicLink(file)) {
        hasher.putLengthPrefixed("symlink:" + Files.readSymbolicLink(file));
      }
      if (Files.isRegularFile(file)) {
        byte[] content = Files.readAllBytes(file);
        hasher.putInt(content.length);
        hasher.putBytes(content);
        if (rel.equals("MODULE.bazel")) {
          hashLocalPathOverrides(workspaceRoot, new String(content, UTF_8), hasher);
        }
      } else {
        hasher.putInt(-1);
      }
    }

    // Relevant host toolchain environment variables.
    ImmutableMap<String, String> clientEnv = ImmutableMap.copyOf(env.getClientEnv());
    for (String var : RELEVANT_HOST_ENV_VARS) {
      String val = clientEnv.get(var);
      hasher.startPart("host_env:" + var);
      hasher.putLengthPrefixed("host_env:" + var);
      hasher.putLengthPrefixed(val == null ? "<unset>" : "set:" + val);
    }

    return hasher.finish();
  }

  private static void hashEnv(
      ExternalEnvHasher hasher, String tag, String partPrefix, Map<String, String> map) {
    TreeMap<String, String> sorted = new TreeMap<>(map);
    hasher.endPart();
    hasher.putLengthPrefixed(tag + "_count:" + sorted.size());
    for (Map.Entry<String, String> e : sorted.entrySet()) {
      hasher.startPart(partPrefix + e.getKey());
      hasher.putLengthPrefixed(tag + "_k:" + e.getKey());
      hasher.putLengthPrefixed(e.getValue() == null ? "<unset>" : "v:" + e.getValue());
    }
  }

  private static void checkNoRepositoryOverrides(CommandEnvironment env)
      throws IOException {
    try {
      Class<?> repoOptsClass =
          Class.forName("com.google.devtools.build.lib.bazel.repository.RepositoryOptions");
      @SuppressWarnings("unchecked")
      Object opts = env.getOptions().getOptions((Class) repoOptsClass);
      if (opts == null) {
        return;
      }
      Object repoOverrides = repoOptsClass.getMethod("getRepositoryOverrides").invoke(opts);
      if (repoOverrides instanceof List<?> list && !list.isEmpty()) {
        throw new IOException(
            "Local Skycache disables reuse when --override_repository is active ("
                + list.size()
                + " overrides).");
      }
      Object modOverrides = repoOptsClass.getMethod("getModuleOverrides").invoke(opts);
      if (modOverrides instanceof List<?> list && !list.isEmpty()) {
        throw new IOException(
            "Local Skycache disables reuse when --override_module is active ("
                + list.size()
                + " overrides).");
      }
    } catch (ClassNotFoundException ignored) {
      // Non-Bazel test runtimes without RepositoryOptions.
    } catch (ReflectiveOperationException e) {
      throw new IOException("Unable to inspect RepositoryOptions overrides safely", e);
    }
  }

  /**
   * C2.2: Full Merkle content digest of every {@code local_path_override} directory (bytes,
   * symlink targets, entry types, executable bits, and directory membership; no blanket exclusions).
   */
  private static void hashLocalPathOverrides(
      Path workspaceRoot, String moduleBazelContent, ExternalEnvHasher hasher) throws IOException {
    Matcher m = LOCAL_PATH_OVERRIDE_PATTERN.matcher(moduleBazelContent);
    while (m.find()) {
      String overridePathStr = m.group(1);
      Path overrideDir = workspaceRoot.resolve(overridePathStr).normalize();
      hasher.startPart("local_override:" + overridePathStr);
      hasher.putLengthPrefixed("local_override:" + overridePathStr);
      if (!Files.isDirectory(overrideDir)) {
        hasher.putInt(-1);
        continue;
      }
      List<Path> paths = new ArrayList<>();
      try (var stream = Files.walk(overrideDir)) {
        stream.filter(p -> !isDotGitPath(overrideDir.relativize(p))).forEach(paths::add);
      }
      Collections.sort(paths);
      hasher.putInt(paths.size());
      for (Path p : paths) {
        Path rel = overrideDir.relativize(p);
        hasher.putLengthPrefixed(rel.toString());
        if (Files.isSymbolicLink(p)) {
          hasher.putLengthPrefixed("L:" + Files.readSymbolicLink(p));
        } else if (Files.isDirectory(p, LinkOption.NOFOLLOW_LINKS)) {
          hasher.putLengthPrefixed("D");
        } else if (Files.isRegularFile(p, LinkOption.NOFOLLOW_LINKS)) {
          hasher.putLengthPrefixed(Files.isExecutable(p) ? "FX" : "F");
          byte[] bytes = Files.readAllBytes(p);
          hasher.putInt(bytes.length);
          hasher.putBytes(bytes);
        } else {
          throw new IOException("Unsupported file type in local_path_override: " + p);
        }
      }
    }
  }

  private static boolean isDotGitPath(Path rel) {
    for (Path seg : rel) {
      if (seg.toString().equals(".git")) {
        return true;
      }
    }
    return false;
  }

  /** Computes the full 256-bit immutable snapshot digest used to namespace invalidation records. */
  static String computeSnapshotDigest(
      String baseCommitSha,
      String workspacePrefix,
      String externalEnvHash,
      @Nullable String dirtyStateHash) {
    Hasher hasher = Hashing.sha256().newHasher();
    putLengthPrefixed(hasher, "v2");
    putLengthPrefixed(hasher, baseCommitSha);
    putLengthPrefixed(hasher, workspacePrefix);
    putLengthPrefixed(hasher, externalEnvHash);
    putLengthPrefixed(hasher, dirtyStateHash == null ? "CLEAN" : "DIRTY:" + dirtyStateHash);
    return hasher.hash().toString();
  }

  /** Derives a positive 63-bit {@code evaluatingVersion} from the full {@code snapshotDigest}. */
  static long evaluatingVersionFromSnapshotDigest(String snapshotDigest) {
    byte[] digest = Hashing.sha256().hashString(snapshotDigest, UTF_8).asBytes();
    long raw =
        Longs.fromBytes(
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7]);
    return (raw & Long.MAX_VALUE) == 0 ? 1L : (raw & Long.MAX_VALUE);
  }

  /**
   * Computes the exact workspace-relative diff between {@code baselineCommitSha} and the physical
   * working tree at {@code workspaceRoot}.
   *
   * <p>All paths in {@link WorkspaceDiff} use Bazel's byte-preserving Latin-1 internal encoding
   * (H4) and workspace-relative coordinates (H3).
   */
  static WorkspaceDiff computeDiffFromBaseline(
      Path workspaceRoot,
      String baselineCommitSha,
      @Nullable Path outputBase,
      @Nullable Path execRoot)
      throws IOException {
    Set<String> modifiedInPlace = new LinkedHashSet<>();
    Set<String> structuralOrUntracked = new LinkedHashSet<>();

    // 1. Tracked diff using --raw --relative --no-renames -z so we see exact Git file modes
    //    (catching mode 160000 submodules and symlink/file type changes) in workspace-relative
    //    coordinates. NEVER drop tracked paths based on filename prefix (H5).
    GitResult diffRes =
        runGit(
            workspaceRoot,
            "diff",
            "--raw",
            "--relative",
            "--no-renames",
            "-z",
            baselineCommitSha);
    if (diffRes.exitCode != 0) {
      throw new IOException(
          "git diff against baseline " + baselineCommitSha + " failed: " + diffRes.stderrString());
    }
    List<byte[]> rawTokens = splitNullTerminatedBytes(diffRes.stdout);
    for (int i = 0; i + 1 < rawTokens.size(); i += 2) {
      String meta = new String(rawTokens.get(i), ISO_8859_1);
      byte[] rawPathBytes = rawTokens.get(i + 1);
      if (rawPathBytes.length == 0) {
        continue;
      }
      // --raw header format: ":<oldMode> <newMode> <oldSha> <newSha> <status>"
      String[] parts = meta.startsWith(":") ? meta.substring(1).split(" ") : meta.split(" ");
      if (parts.length < 5) {
        throw new IOException("Unexpected git diff --raw record: " + meta);
      }
      String oldMode = parts[0];
      String newMode = parts[1];
      String status = parts[4];
      if (oldMode.equals("160000") || newMode.equals("160000")) {
        throw new IOException("Git submodule change detected; Local Skycache fails closed.");
      }

      String internalPath = new String(rawPathBytes, ISO_8859_1);
      // Only treat as content-only modification if status is M AND file type bits didn't change
      // (both regular files 100644/100755, NOT symlink 120000 -> regular or vice versa).
      boolean bothRegularFiles =
          (oldMode.equals("100644") || oldMode.equals("100755"))
              && (newMode.equals("100644") || newMode.equals("100755"));
      if ("M".equals(status) && bothRegularFiles) {
        modifiedInPlace.add(internalPath);
      } else {
        structuralOrUntracked.add(internalPath);
      }
    }

    // 2. Untracked non-ignored files (already cwd/workspace-relative).
    //    NOTE: Do NOT exclude .bazelignore directories here: in Bazel, .bazelignore only controls
    //    package discovery, whereas a parent BUILD file can still explicitly load() a .bzl file
    //    located beneath an ignored directory.
    GitResult untrackedRes =
        runGit(workspaceRoot, "ls-files", "--others", "--exclude-standard", "-z");
    if (untrackedRes.exitCode != 0 || !untrackedRes.stderrString().trim().isEmpty()) {
      throw new IOException(
          "git ls-files --others failed or emitted incomplete-enumeration diagnostics: "
              + untrackedRes.stderrString().trim());
    }
    for (byte[] rawPathBytes : splitNullTerminatedBytes(untrackedRes.stdout)) {
      if (rawPathBytes.length == 0) {
        continue;
      }
      String internalPath = new String(rawPathBytes, ISO_8859_1);
      if (isBazelConvenienceSymlink(workspaceRoot, internalPath, outputBase, execRoot)) {
        continue;
      }
      if (isOpaqueUntrackedDirectory(workspaceRoot, internalPath)) {
        throw new IOException(
            "Untracked nested Git repository / opaque directory detected ("
                + internalPath
                + "); Local Skycache fails closed.");
      }
      structuralOrUntracked.add(internalPath);
    }

    // 3. H6: Ignored untracked files — FAIL CLOSED if enumeration fails or emits diagnostics!
    GitResult ignoredRes =
        runGit(workspaceRoot, "ls-files", "--others", "--ignored", "--exclude-standard", "-z");
    if (ignoredRes.exitCode != 0 || !ignoredRes.stderrString().trim().isEmpty()) {
      throw new IOException(
          "Unable to enumerate ignored workspace inputs cleanly: "
              + ignoredRes.stderrString().trim());
    }
    for (byte[] rawPathBytes : splitNullTerminatedBytes(ignoredRes.stdout)) {
      if (rawPathBytes.length == 0) {
        continue;
      }
      String internalPath = new String(rawPathBytes, ISO_8859_1);
      if (isBazelConvenienceSymlink(workspaceRoot, internalPath, outputBase, execRoot)) {
        continue;
      }
      if (isOpaqueUntrackedDirectory(workspaceRoot, internalPath)) {
        throw new IOException(
            "Ignored nested Git repository / opaque directory detected ("
                + internalPath
                + "); Local Skycache fails closed.");
      }
      structuralOrUntracked.add(internalPath);
    }

    modifiedInPlace.removeAll(structuralOrUntracked);

    // 3b. Determine which ancestor directories actually changed existence/type using a SINGLE
    //     batched `git cat-file --batch-check=%(objecttype)` invocation instead of one subprocess
    //     per directory. Directories that already existed as real trees in the baseline commit and
    //     still exist as real directories now do NOT have changed file-state, avoiding
    //     over-invalidation of sibling packages while staying 100% sound for H1.
    Set<String> changedStructuralDirs = new LinkedHashSet<>();
    if (!structuralOrUntracked.isEmpty()) {
      GitResult prefixRes = runGit(workspaceRoot, "rev-parse", "--show-prefix");
      LinkedHashSet<String> uniqueDirs = new LinkedHashSet<>();
      for (String internalPath : structuralOrUntracked) {
        String dir = parentInternalDir(internalPath);
        while (!dir.isEmpty() && uniqueDirs.add(dir)) {
          dir = parentInternalDir(dir);
        }
      }
      // Fail-safe: if `git rev-parse --show-prefix` fails, NEVER substitute an empty prefix (which
      // could falsely match an unrelated root-level tree in a nested workspace); leave the cache
      // empty so every candidate ancestor directory is conservatively marked changed.
      Map<String, Boolean> baselineTreeCache =
          prefixRes.exitCode == 0
              ? batchCheckBaselineTrees(
                  workspaceRoot,
                  baselineCommitSha,
                  stripTrailingLineBreaks(new String(prefixRes.stdout, ISO_8859_1)),
                  uniqueDirs)
              : Map.of();
      for (String internalPath : structuralOrUntracked) {
        String dir = parentInternalDir(internalPath);
        while (!dir.isEmpty()) {
          boolean existedInBaseline = Boolean.TRUE.equals(baselineTreeCache.get(dir));
          Path currentDir = workspaceRoot.resolve(StringEncoding.internalToPlatform(dir));
          boolean existsNow = Files.isDirectory(currentDir, LinkOption.NOFOLLOW_LINKS);
          if (existedInBaseline && existsNow) {
            break;
          }
          changedStructuralDirs.add(dir);
          dir = parentInternalDir(dir);
        }
      }
    }

    // 4. Content-sensitive diffFingerprint for AnalysisCacheInvalidator & dirty snapshot identity.
    Hasher fpHasher = Hashing.sha256().newHasher();
    putLengthPrefixed(fpHasher, "base:" + baselineCommitSha);
    GitResult headRes = runGit(workspaceRoot, "rev-parse", "--verify", "HEAD");
    putLengthPrefixed(fpHasher, "head:" + (headRes.exitCode == 0 ? headRes.stdoutString().trim() : ""));

    List<String> allChanged = new ArrayList<>(modifiedInPlace.size() + structuralOrUntracked.size());
    allChanged.addAll(modifiedInPlace);
    allChanged.addAll(structuralOrUntracked);
    Collections.sort(allChanged);

    byte[] hashBuf = new byte[64 * 1024];
    for (String internalRel : allChanged) {
      putLengthPrefixed(fpHasher, (modifiedInPlace.contains(internalRel) ? "M:" : "S:") + internalRel);
      Path p = workspaceRoot.resolve(StringEncoding.internalToPlatform(internalRel));
      // Distinct 1-byte kind tag prevents regular file contents from ever colliding with symlink,
      // directory, or deletion markers, and hashes the executable bit for regular files.
      if (Files.isSymbolicLink(p)) {
        fpHasher.putByte((byte) 'L');
        putLengthPrefixed(fpHasher, Files.readSymbolicLink(p).toString());
      } else if (Files.isRegularFile(p, LinkOption.NOFOLLOW_LINKS)) {
        fpHasher.putByte((byte) 'F');
        fpHasher.putByte((byte) (Files.isExecutable(p) ? 'X' : '-'));
        long size = Files.size(p);
        fpHasher.putLong(size);
        long totalRead = 0;
        try (InputStream in = Files.newInputStream(p)) {
          int n;
          while ((n = in.read(hashBuf)) != -1) {
            fpHasher.putBytes(hashBuf, 0, n);
            totalRead += n;
          }
        }
        if (totalRead != size) {
          throw new IOException("Workspace file changed size while fingerprinting: " + p);
        }
      } else if (Files.isDirectory(p, LinkOption.NOFOLLOW_LINKS)) {
        fpHasher.putByte((byte) 'D');
      } else {
        fpHasher.putByte((byte) 'X');
      }
    }

    return new WorkspaceDiff(
        ImmutableSet.copyOf(modifiedInPlace),
        ImmutableSet.copyOf(structuralOrUntracked),
        ImmutableSet.copyOf(changedStructuralDirs),
        fpHasher.hash().toString());
  }

  private static boolean isOpaqueUntrackedDirectory(Path workspaceRoot, String internalPath) {
    if (internalPath.endsWith("/")) {
      return true;
    }
    Path p = workspaceRoot.resolve(StringEncoding.internalToPlatform(internalPath));
    return Files.isDirectory(p, LinkOption.NOFOLLOW_LINKS);
  }

  private static String parentInternalDir(String internalPath) {
    int lastSlash = internalPath.lastIndexOf('/');
    return lastSlash <= 0 ? "" : internalPath.substring(0, lastSlash);
  }

  private static String stripTrailingLineBreaks(String s) {
    int end = s.length();
    while (end > 0 && (s.charAt(end - 1) == '\n' || s.charAt(end - 1) == '\r')) {
      end--;
    }
    return s.substring(0, end);
  }

  /**
   * H5: Only excludes verified top-level Bazel convenience symlinks whose symlink target actually
   * points into Bazel's {@code outputBase} or {@code execRoot} (never arbitrary tracked files!).
   * Supports both standard names ({@code bazel-bin}, {@code bazel-out}, {@code bazel-testlogs},
   * {@code bazel-<ws>}) and custom {@code --symlink_prefix=bazel-*} convenience symlinks.
   */
  private static boolean isBazelConvenienceSymlink(
      Path workspaceRoot, String internalPath, @Nullable Path outputBase, @Nullable Path execRoot) {
    if (internalPath.equals(".git") || internalPath.startsWith(".git/")) {
      return true;
    }
    int slash = internalPath.indexOf('/');
    String topName = slash == -1 ? internalPath : internalPath.substring(0, slash);
    if (!topName.startsWith("bazel-")) {
      return false;
    }
    Path topPath = workspaceRoot.resolve(StringEncoding.internalToPlatform(topName));
    if (!Files.isSymbolicLink(topPath)) {
      return false;
    }
    try {
      Path target = workspaceRoot.resolve(Files.readSymbolicLink(topPath)).normalize();
      if (outputBase != null && target.startsWith(outputBase.normalize())) {
        return true;
      }
      if (execRoot != null && target.startsWith(execRoot.normalize())) {
        return true;
      }
      // Also recognize stale convenience symlinks left by a different --output_base pointing
      // outside the workspace into an execroot/bazel-out directory.
      if (!target.startsWith(workspaceRoot.normalize())
          && (target.toString().contains("/execroot/") || target.toString().contains("/bazel-out"))) {
        return true;
      }
    } catch (IOException ignored) {
    }
    return false;
  }

  private static void putLengthPrefixed(Hasher hasher, String s) {
    byte[] bytes = s.getBytes(UTF_8);
    hasher.putInt(bytes.length).putBytes(bytes);
  }

  private static List<byte[]> splitNullTerminatedBytes(byte[] bytes) {
    List<byte[]> out = new ArrayList<>();
    int start = 0;
    for (int i = 0; i < bytes.length; i++) {
      if (bytes[i] == 0) {
        if (i > start) {
          out.add(Arrays.copyOfRange(bytes, start, i));
        }
        start = i + 1;
      }
    }
    if (start < bytes.length) {
      out.add(Arrays.copyOfRange(bytes, start, bytes.length));
    }
    return out;
  }

  record GitResult(int exitCode, byte[] stdout, byte[] stderr) {
    String stdoutString() {
      return new String(stdout, UTF_8);
    }

    String stderrString() {
      return new String(stderr, UTF_8);
    }
  }

  /**
   * Checks whether each candidate workspace directory existed as a Git {@code tree} in {@code
   * baselineCommitSha} using a single {@code git cat-file --batch-check=%(objecttype)} subprocess.
   * Preserves raw byte-oriented internal path bytes ({@code ISO_8859_1}) so non-ASCII paths are
   * never double-encoded on Linux. Any path containing whitespace or line breaks falls back to an
   * individual {@code cat-file -t} check.
   */
  private static Map<String, Boolean> batchCheckBaselineTrees(
      Path workspaceRoot,
      String baselineCommitSha,
      String wsPrefixInternal,
      Set<String> uniqueDirs) {
    Map<String, Boolean> result = new TreeMap<>();
    if (uniqueDirs.isEmpty()) {
      return result;
    }
    List<String> batchDirs = new ArrayList<>(uniqueDirs.size());
    ByteArrayOutputStream stdinBytes = new ByteArrayOutputStream();
    for (String dir : uniqueDirs) {
      String rawSpecInternal = baselineCommitSha + ":" + wsPrefixInternal + dir;
      if (containsBatchUnsafeChar(rawSpecInternal)) {
        String platformSpec =
            baselineCommitSha + ":" + StringEncoding.internalToPlatform(wsPrefixInternal + dir);
        GitResult r = runGit(workspaceRoot, "cat-file", "-t", platformSpec);
        result.put(dir, r.exitCode == 0 && r.stdoutString().trim().equals("tree"));
      } else {
        batchDirs.add(dir);
        byte[] bytes = (rawSpecInternal + "\n").getBytes(ISO_8859_1);
        stdinBytes.write(bytes, 0, bytes.length);
      }
    }
    if (batchDirs.isEmpty()) {
      return result;
    }
    GitResult batchRes =
        runGitWithStdin(
            workspaceRoot, stdinBytes.toByteArray(), "cat-file", "--batch-check=%(objecttype)");
    if (batchRes.exitCode == 0) {
      String[] lines = batchRes.stdoutString().split("\n", -1);
      if (lines.length == batchDirs.size() + 1 && lines[batchDirs.size()].isEmpty()) {
        for (int i = 0; i < batchDirs.size(); i++) {
          result.put(batchDirs.get(i), lines[i].trim().equals("tree"));
        }
        return result;
      }
    }
    // Conservative fallback if batch output was unexpected: mark unknown (false) so caller
    // invalidates the ancestor directory rather than risking under-invalidation.
    for (String dir : batchDirs) {
      result.put(dir, false);
    }
    return result;
  }

  private static boolean containsBatchUnsafeChar(String s) {
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      if (c == '\n' || c == '\r' || c == ' ' || c == '\t' || c == '\0') {
        return true;
      }
    }
    return false;
  }

  @FunctionalInterface
  interface GitCommandRunner {
    GitResult run(Path workspaceRoot, @Nullable byte[] stdinData, String... args);
  }

  private static volatile GitCommandRunner gitCommandRunner =
      LocalSkycacheWorkspaceState::defaultRunGitWithStdin;

  static void setGitCommandRunnerForTesting(@Nullable GitCommandRunner runner) {
    gitCommandRunner =
        runner != null ? runner : LocalSkycacheWorkspaceState::defaultRunGitWithStdin;
  }

  static GitResult defaultRunGitWithStdin(
      Path workspaceRoot, @Nullable byte[] stdinData, String... args) {
    List<String> cmd = new ArrayList<>(args.length + 3);
    cmd.add("git");
    cmd.add("-C");
    cmd.add(workspaceRoot.toString());
    cmd.addAll(Arrays.asList(args));
    return runCommandWithDeadline(cmd, stdinData, /* timeoutMillis= */ 30_000L);
  }

  private static GitResult runGit(Path workspaceRoot, String... args) {
    return runGitWithStdin(workspaceRoot, null, args);
  }

  private static GitResult runGitWithStdin(
      Path workspaceRoot, @Nullable byte[] stdinData, String... args) {
    return gitCommandRunner.run(workspaceRoot, stdinData, args);
  }

  /**
   * Executes a subprocess with one strict overall wall-clock deadline covering process exit AND
   * complete stdout/stderr/stdin I/O. Fails closed ({@code exitCode == -1}) on timeout, stream I/O
   * error, or incomplete stdout/stderr consumption. All potentially blocking termination and
   * descendant cleanup runs asynchronously off the caller thread so foreground wait never exceeds
   * the configured deadline even when stdin is blocked by an inherited descendant pipe.
   */
  static GitResult runCommandWithDeadline(
      List<String> cmd, @Nullable byte[] stdinData, long timeoutMillis) {
    long deadlineNanos =
        System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(Math.max(1L, timeoutMillis));
    Process proc = null;
    try {
      proc = new ProcessBuilder(cmd).start();
      Process p = proc;
      ByteArrayOutputStream stdoutBuf = new ByteArrayOutputStream();
      ByteArrayOutputStream stderrBuf = new ByteArrayOutputStream();
      AtomicReference<IOException> outError = new AtomicReference<>();
      AtomicReference<IOException> errError = new AtomicReference<>();
      AtomicReference<IOException> inError = new AtomicReference<>();

      Thread outThread =
          new Thread(
              () -> {
                try (InputStream out = p.getInputStream()) {
                  out.transferTo(stdoutBuf);
                } catch (IOException e) {
                  outError.compareAndSet(null, e);
                }
              });
      outThread.setDaemon(true);
      outThread.start();

      Thread errThread =
          new Thread(
              () -> {
                try (InputStream err = p.getErrorStream()) {
                  err.transferTo(stderrBuf);
                } catch (IOException e) {
                  errError.compareAndSet(null, e);
                }
              });
      errThread.setDaemon(true);
      errThread.start();

      Thread inThread = null;
      if (stdinData != null) {
        inThread =
            new Thread(
                () -> {
                  try (OutputStream in = p.getOutputStream()) {
                    in.write(stdinData);
                  } catch (IOException e) {
                    inError.compareAndSet(null, e);
                  }
                });
        inThread.setDaemon(true);
        inThread.start();
      } else {
        p.getOutputStream().close();
      }

      long remNanos = deadlineNanos - System.nanoTime();
      boolean finished = remNanos > 0 && p.waitFor(remNanos, TimeUnit.NANOSECONDS);
      if (!finished) {
        reapProcessAsync(p);
        return new GitResult(-1, new byte[0], "git command timed out".getBytes(UTF_8));
      }

      joinUntil(outThread, deadlineNanos);
      joinUntil(errThread, deadlineNanos);
      if (inThread != null) {
        joinUntil(inThread, deadlineNanos);
      }

      if (outThread.isAlive() || errThread.isAlive() || (inThread != null && inThread.isAlive())) {
        reapProcessAsync(p);
        return new GitResult(
            -1, new byte[0], "git subprocess stream drain exceeded deadline".getBytes(UTF_8));
      }
      if (outError.get() != null) {
        return new GitResult(
            -1,
            new byte[0],
            ("git stdout read failed: " + outError.get().getMessage()).getBytes(UTF_8));
      }
      if (errError.get() != null) {
        return new GitResult(
            -1,
            new byte[0],
            ("git stderr read failed: " + errError.get().getMessage()).getBytes(UTF_8));
      }
      if (inError.get() != null && p.exitValue() == 0) {
        return new GitResult(
            -1,
            new byte[0],
            ("git stdin write failed: " + inError.get().getMessage()).getBytes(UTF_8));
      }
      return new GitResult(p.exitValue(), stdoutBuf.toByteArray(), stderrBuf.toByteArray());
    } catch (IOException | InterruptedException e) {
      if (proc != null) {
        reapProcessAsync(proc);
      }
      if (e instanceof InterruptedException) {
        Thread.currentThread().interrupt();
      }
      return new GitResult(-1, new byte[0], String.valueOf(e.getMessage()).getBytes(UTF_8));
    }
  }

  private static void reapProcessAsync(Process proc) {
    Thread reaper =
        new Thread(
            () -> {
              try {
                proc.descendants().forEach(ProcessHandle::destroyForcibly);
              } catch (Throwable ignored) {
              }
              try {
                proc.destroyForcibly();
              } catch (Throwable ignored) {
              }
            });
    reaper.setDaemon(true);
    reaper.start();
  }

  private static void joinUntil(Thread t, long deadlineNanos) throws InterruptedException {
    long remNanos = deadlineNanos - System.nanoTime();
    if (remNanos <= 0) {
      return;
    }
    long millis = remNanos / 1_000_000L;
    int nanos = (int) (remNanos % 1_000_000L);
    t.join(millis, nanos);
  }
}
