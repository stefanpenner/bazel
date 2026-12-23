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

import com.google.common.flogger.GoogleLogger;
import com.sun.management.HotSpotDiagnosticMXBean;
import java.lang.management.ManagementFactory;

/**
 * Runs a garbage collection that returns free heap to the operating system.
 *
 * <p>By default, HotSpot keeps up to 70% of the heap free after a full collection, so an idle server
 * holds memory that it does not use. This class lowers the free ratios for one collection only. The
 * next command then runs with the configured ratios.
 *
 * <p>HotSpot rejects any change that makes the minimum ratio larger than the maximum ratio. The
 * minimum is therefore lowered first and restored last.
 */
final class HeapShrinkingGc {
  private static final GoogleLogger logger = GoogleLogger.forEnclosingClass();

  static final String MIN_HEAP_FREE_RATIO = "MinHeapFreeRatio";
  static final String MAX_HEAP_FREE_RATIO = "MaxHeapFreeRatio";
  static final int IDLE_MIN_HEAP_FREE_RATIO = 20;
  static final int IDLE_MAX_HEAP_FREE_RATIO = 30;

  /** Access to the manageable integer options of the running VM. */
  interface VmOptions {
    int get(String name);

    void set(String name, int value);
  }

  /** The options of this VM. Every method throws {@link RuntimeException} if it has no support. */
  static final class HotSpotVmOptions implements VmOptions {
    @Override
    public int get(String name) {
      return Integer.parseInt(bean().getVMOption(name).getValue());
    }

    @Override
    public void set(String name, int value) {
      bean().setVMOption(name, Integer.toString(value));
    }

    private static HotSpotDiagnosticMXBean bean() {
      HotSpotDiagnosticMXBean bean =
          ManagementFactory.getPlatformMXBean(HotSpotDiagnosticMXBean.class);
      if (bean == null) {
        throw new UnsupportedOperationException("The VM has no HotSpotDiagnosticMXBean");
      }
      return bean;
    }
  }

  private final VmOptions options;
  private final Runnable gc;

  HeapShrinkingGc(VmOptions options, Runnable gc) {
    this.options = options;
    this.gc = gc;
  }

  /**
   * Runs the collection once. A VM that rejects the ratios still gets a plain collection, because an
   * unchecked exception from an idle task stops the server.
   */
  void run() {
    int originalMin;
    int originalMax;
    try {
      originalMin = options.get(MIN_HEAP_FREE_RATIO);
      originalMax = options.get(MAX_HEAP_FREE_RATIO);
    } catch (RuntimeException e) {
      logger.atInfo().withCause(e).log("Cannot read the heap free ratios");
      gc.run();
      return;
    }
    try {
      // Never raise a ratio that the user configured below the idle value.
      if (trySet(MIN_HEAP_FREE_RATIO, Math.min(originalMin, IDLE_MIN_HEAP_FREE_RATIO))) {
        trySet(MAX_HEAP_FREE_RATIO, Math.min(originalMax, IDLE_MAX_HEAP_FREE_RATIO));
      }
      gc.run();
    } finally {
      trySet(MAX_HEAP_FREE_RATIO, originalMax);
      trySet(MIN_HEAP_FREE_RATIO, originalMin);
    }
  }

  private boolean trySet(String name, int value) {
    try {
      options.set(name, value);
      return true;
    } catch (RuntimeException e) {
      logger.atWarning().withCause(e).log("Cannot set %s to %d", name, value);
      return false;
    }
  }
}
