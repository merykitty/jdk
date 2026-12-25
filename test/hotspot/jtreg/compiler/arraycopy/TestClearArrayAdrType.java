/*
 * Copyright (c) 2027, Oracle and/or its affiliates. All rights reserved.
 * DO NOT ALTER OR REMOVE COPYRIGHT NOTICES OR THIS FILE HEADER.
 *
 * This code is free software; you can redistribute it and/or modify it
 * under the terms of the GNU General Public License version 2 only, as
 * published by the Free Software Foundation.
 *
 * This code is distributed in the hope that it will be useful, but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
 * FITNESS FOR A PARTICULAR PURPOSE.  See the GNU General Public License
 * version 2 for more details (a copy is included in the LICENSE file that
 * accompanied this code).
 *
 * You should have received a copy of the GNU General Public License version
 * 2 along with this work; if not, write to the Free Software Foundation,
 * Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301 USA.
 *
 * Please contact Oracle, 500 Oracle Parkway, Redwood Shores, CA 94065 USA
 * or visit www.oracle.com if you need additional information or have any
 * questions.
 */
package compiler.arraycopy;

import java.util.Arrays;
import jdk.test.lib.Asserts;

/*
 * @test
 * @bug 8401047
 * @summary Matcher::find_shared_post_visit restructures the graph, making it impossible for
 *          ClearArrayNode to consistently find its pointer input, so it should cache the result
 *          upon construction.
 * @library /test/lib
 * @run main ${test.main.class}
 * @run main/othervm -Xbatch -XX:-TieredCompilation -XX:CompileOnly=${test.main.class}::test
 *                   ${test.main.class}
 */
public class TestClearArrayAdrType {
    private static long test(int x) {
        long[] a = new long[4];
        long[] b = new long[6];
        System.arraycopy(a, x & 1, b, 2, 4); // throws for odd x: uncommon trap, recompilation
        long[] c = new long[7]; // non-escaping, tightly coupled copy destination
        System.arraycopy(b, 0, c, x & 1, 3 + (x & 1)); // expanded with ClearArray zeroing of the rest of c
        long[] d = Arrays.copyOf(a, 6); // d[0] becomes a plain load of a[0]
        return c[0] + d[0];
    }

    public static void main(String[] args) {
        long s = 0;
        for (int i = 0; i < 20000; i++) {
            try {
                s += test(i);
            } catch (RuntimeException e) {
                s += 1;
            }
        }
        Asserts.assertEQ(10000L, s);
    }
}
