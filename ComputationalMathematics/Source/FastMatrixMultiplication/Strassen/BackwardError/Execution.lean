/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.ClassicalError
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.ErrorRelations
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.RecursiveMatrix

namespace NumStability

/-!
# Recursive Strassen execution

This module defines the literal recursively rounded Strassen evaluator. Its
base case uses conventional rounded multiplication and every block operation
follows the evaluation order of.
-/

/-- Literal recursive Strassen evaluation.  The base case calls the actual
left-to-right rounded dot-product matrix multiplication; every block sum and
output recombination is rounded entrywise in the order. -/
noncomputable def FlStrassenRecursive (fp : FPModel) (r : ℕ) :
    (depth : ℕ) → RecursiveMatrixProductType r depth →
      RecursiveMatrixProductType r depth → RecursiveMatrixProductType r depth
  | 0, A, B => FlMatrixMul fp A B
  | depth + 1, A, B =>
      let p1 := FlStrassenRecursive fp r depth
        (RecursiveFlAdd fp r depth A.c11 A.c22)
        (RecursiveFlAdd fp r depth B.c11 B.c22)
      let p2 := FlStrassenRecursive fp r depth
        (RecursiveFlAdd fp r depth A.c21 A.c22) B.c11
      let p3 := FlStrassenRecursive fp r depth A.c11
        (RecursiveFlSub fp r depth B.c12 B.c22)
      let p4 := FlStrassenRecursive fp r depth A.c22
        (RecursiveFlSub fp r depth B.c21 B.c11)
      let p5 := FlStrassenRecursive fp r depth
        (RecursiveFlAdd fp r depth A.c11 A.c12) B.c22
      let p6 := FlStrassenRecursive fp r depth
        (RecursiveFlSub fp r depth A.c21 A.c11)
        (RecursiveFlAdd fp r depth B.c11 B.c12)
      let p7 := FlStrassenRecursive fp r depth
        (RecursiveFlSub fp r depth A.c12 A.c22)
        (RecursiveFlAdd fp r depth B.c21 B.c22)
      { c11 := RecursiveFlAdd fp r depth
          (RecursiveFlSub fp r depth
            (RecursiveFlAdd fp r depth p1 p4) p5) p7
        c12 := RecursiveFlAdd fp r depth p3 p5
        c21 := RecursiveFlAdd fp r depth p2 p4
        c22 := RecursiveFlAdd fp r depth
          (RecursiveFlSub fp r depth
            (RecursiveFlAdd fp r depth p1 p3) p2) p6 }

end NumStability
