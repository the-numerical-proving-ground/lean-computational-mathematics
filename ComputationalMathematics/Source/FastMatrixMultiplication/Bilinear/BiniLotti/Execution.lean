/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.Basic
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.BiniLotti.RecursiveAlgebra
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.MillerWeights

namespace NumStability

open scoped Topology BigOperators
open Filter

/-!
# Bini--Lotti execution

The literal recursive evaluator and exact majorant recurrence for the Bini--Lotti bilinear algorithm.
-/

def BiniFlattenBlock {h depth : ℕ}
    (A : BiniMatrix h (depth + 1)) (q : Fin (h * h)) :
    BiniMatrix h depth :=
  A (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

noncomputable def BiniExactLevel {h t depth : ℕ}
    (alg : FastMatrixProductBilinearAlgorithm h t)
    (A B : BiniMatrix h (depth + 1)) :
    BiniMatrix h (depth + 1) :=
  fun i j ↦ BiniExactDot h t depth (alg.W i j) (fun k ↦
    biniMul h depth
      (BiniExactDot h (h * h) depth (MillerFlattenU alg k)
        (BiniFlattenBlock A))
      (BiniExactDot h (h * h) depth (MillerFlattenV alg k)
        (BiniFlattenBlock B)))

/-- The noncommutative correctness condition required by. It
is solely an exact tensor identity; no numerical-error conclusion is assumed. -/
def FastMatrixProductBilinearAlgorithm.IsNoncommutativeCorrect {h t : ℕ}
    (alg : FastMatrixProductBilinearAlgorithm h t) : Prop :=
  ∀ depth (A B : BiniMatrix h (depth + 1)),
    BiniExactLevel alg A B = biniMul h (depth + 1) A B

noncomputable def BiniFlEvaluate
    (fp : FPModel) {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) :
    ∀ depth, BiniMatrix h depth → BiniMatrix h depth →
      BiniMatrix h depth
  | 0, A, B => fp.fl_mul A B
  | depth + 1, A, B =>
      let Xhat := fun k : Fin t ↦
        biniFlDot fp h (h * h) depth (MillerFlattenU alg k)
          (BiniFlattenBlock A)
      let Yhat := fun k : Fin t ↦
        biniFlDot fp h (h * h) depth (MillerFlattenV alg k)
          (BiniFlattenBlock B)
      let P := fun k : Fin t ↦
        BiniFlEvaluate fp alg depth (Xhat k) (Yhat k)
      fun i j ↦ biniFlDot fp h t depth (alg.W i j) P

noncomputable def BiniProductErrorCore (N e g : ℝ) : ℝ :=
  N * g + N * (1 + g) * g + e * (1 + g) ^ 2

noncomputable def BiniProductNormCore (N e g : ℝ) : ℝ :=
  (N + e) * (1 + g) ^ 2

noncomputable def BiniStepMajorant
    (K N e g gt : ℝ) : ℝ :=
  K * (BiniProductErrorCore N e g +
    gt * BiniProductNormCore N e g)

noncomputable def BiniExactMajorant
    (fp : FPModel) {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t) : ℕ → ℝ
  | 0 => fp.u
  | depth + 1 =>
      BiniStepMajorant (MillerWeightTotal alg)
        ((h ^ depth : ℕ) : ℝ) (BiniExactMajorant fp alg depth)
        (gamma fp (h * h)) (gamma fp t)

end NumStability
