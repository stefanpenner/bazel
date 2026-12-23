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
package com.google.devtools.build.lib.server;

import static com.google.common.truth.Truth.assertThat;
import static com.google.devtools.build.lib.server.HeapShrinkingGc.MAX_HEAP_FREE_RATIO;
import static com.google.devtools.build.lib.server.HeapShrinkingGc.MIN_HEAP_FREE_RATIO;
import static org.junit.Assert.assertThrows;

import com.google.devtools.build.lib.server.HeapShrinkingGc.HotSpotVmOptions;
import com.google.devtools.build.lib.server.HeapShrinkingGc.VmOptions;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.JUnit4;

/** Tests for the heap free ratios that {@link GcAndInternerShrinkingIdleTask} uses. */
@RunWith(JUnit4.class)
public final class GcAndInternerShrinkingIdleTaskTest {

  /** Rejects the same option values as HotSpot: the minimum must never exceed the maximum. */
  private static final class FakeVmOptions implements VmOptions {
    private final Map<String, Integer> values = new LinkedHashMap<>();
    private final List<String> writes = new ArrayList<>();
    private String rejectedWrite = "";
    private boolean readable = true;

    FakeVmOptions(int min, int max) {
      values.put(MIN_HEAP_FREE_RATIO, min);
      values.put(MAX_HEAP_FREE_RATIO, max);
    }

    @Override
    public int get(String name) {
      if (!readable) {
        throw new IllegalArgumentException("VM option does not exist: " + name);
      }
      return values.get(name);
    }

    @Override
    public void set(String name, int value) {
      String write = name + "=" + value;
      if (write.equals(rejectedWrite)) {
        throw new IllegalArgumentException("rejected: " + write);
      }
      Map<String, Integer> next = new LinkedHashMap<>(values);
      next.put(name, value);
      if (next.get(MIN_HEAP_FREE_RATIO) > next.get(MAX_HEAP_FREE_RATIO)) {
        throw new IllegalArgumentException("min > max: " + next);
      }
      values.putAll(next);
      writes.add(write);
    }

    List<Integer> ratios() {
      return List.copyOf(values.values());
    }
  }

  private final List<List<Integer>> ratiosDuringGc = new ArrayList<>();

  private void runTask(FakeVmOptions options) {
    new GcAndInternerShrinkingIdleTask(
            /* stateKeptAfterBuild= */ true, options, () -> ratiosDuringGc.add(options.ratios()))
        .run();
  }

  @Test
  public void run_lowersRatiosDuringGcAndRestoresThem() {
    FakeVmOptions options = new FakeVmOptions(40, 70);

    runTask(options);

    assertThat(ratiosDuringGc).containsExactly(List.of(20, 30));
    assertThat(options.ratios()).containsExactly(40, 70).inOrder();
    assertThat(options.writes)
        .containsExactly(
            "MinHeapFreeRatio=20",
            "MaxHeapFreeRatio=30",
            "MaxHeapFreeRatio=70",
            "MinHeapFreeRatio=40")
        .inOrder();
  }

  @Test
  public void run_gcThrows_restoresRatiosAndPropagates() {
    FakeVmOptions options = new FakeVmOptions(40, 70);
    IllegalStateException failure = new IllegalStateException("gc failed");
    var task =
        new GcAndInternerShrinkingIdleTask(
            /* stateKeptAfterBuild= */ true,
            options,
            () -> {
              ratiosDuringGc.add(options.ratios());
              throw failure;
            });

    assertThat(assertThrows(IllegalStateException.class, task::run)).isSameInstanceAs(failure);

    assertThat(ratiosDuringGc).containsExactly(List.of(20, 30));
    assertThat(options.ratios()).containsExactly(40, 70).inOrder();
  }

  @Test
  public void run_neverRaisesConfiguredRatios() {
    FakeVmOptions options = new FakeVmOptions(5, 10);

    runTask(options);

    assertThat(ratiosDuringGc).containsExactly(List.of(5, 10));
    assertThat(options.ratios()).containsExactly(5, 10).inOrder();
  }

  @Test
  public void run_everyPairOfRatiosIsRestored() {
    for (int min = 0; min <= 100; min += 5) {
      for (int max = min; max <= 100; max += 5) {
        FakeVmOptions options = new FakeVmOptions(min, max);
        ratiosDuringGc.clear();
        runTask(options);
        assertThat(ratiosDuringGc).containsExactly(List.of(Math.min(min, 20), Math.min(max, 30)));
        assertThat(options.ratios()).containsExactly(min, max).inOrder();
      }
    }
  }

  @Test
  public void run_unreadableOptions_stillCollects() {
    FakeVmOptions options = new FakeVmOptions(40, 70);
    options.readable = false;

    runTask(options);

    assertThat(ratiosDuringGc).hasSize(1);
    assertThat(options.writes).isEmpty();
  }

  @Test
  public void run_rejectedWrite_stillCollectsAndRestores() {
    for (String rejected : List.of("MinHeapFreeRatio=20", "MaxHeapFreeRatio=30")) {
      FakeVmOptions options = new FakeVmOptions(40, 70);
      options.rejectedWrite = rejected;
      ratiosDuringGc.clear();

      runTask(options);

      assertThat(ratiosDuringGc).hasSize(1);
      assertThat(options.ratios()).containsExactly(40, 70).inOrder();
    }
  }

  @Test
  public void run_realVm_lowersAndRestoresRatios() {
    HotSpotVmOptions options = new HotSpotVmOptions();
    int min = options.get(MIN_HEAP_FREE_RATIO);
    int max = options.get(MAX_HEAP_FREE_RATIO);
    List<Integer> duringGc = new ArrayList<>();

    new GcAndInternerShrinkingIdleTask(
            /* stateKeptAfterBuild= */ true,
            options,
            () -> {
              System.gc();
              duringGc.add(options.get(MIN_HEAP_FREE_RATIO));
              duringGc.add(options.get(MAX_HEAP_FREE_RATIO));
            })
        .run();

    assertThat(duringGc).containsExactly(Math.min(min, 20), Math.min(max, 30)).inOrder();
    assertThat(options.get(MIN_HEAP_FREE_RATIO)).isEqualTo(min);
    assertThat(options.get(MAX_HEAP_FREE_RATIO)).isEqualTo(max);
  }
}
