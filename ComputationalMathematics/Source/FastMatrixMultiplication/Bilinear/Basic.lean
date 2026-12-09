/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

namespace NumStability

open scoped BigOperators

/-!
# Bilinear algorithms

The abstract bilinear multiplication algorithm of.
-/

section BilinearAlgorithm

/-- : exact data of a bilinear noncommutative
algorithm.  The scalar coefficient ring is kept separate from the block ring;
the external Bini--Lotti stability constants are not invented here. -/
structure FastMatrixProductBilinearAlgorithm (h t : ℕ) where
  U : Fin t → Fin h → Fin h → ℝ
  V : Fin t → Fin h → Fin h → ℝ
  W : Fin h → Fin h → Fin t → ℝ

/-- the `k`th nonscalar product formed from the two
coefficient-weighted input matrices. -/
noncomputable def BilinearProduct {h t : ℕ}
    (alg : FastMatrixProductBilinearAlgorithm h t)
    (A B : Matrix (Fin h) (Fin h) ℝ) (k : Fin t) : ℝ :=
  (∑ i : Fin h, ∑ j : Fin h, alg.U k i j * A i j) *
    (∑ i : Fin h, ∑ j : Fin h, alg.V k i j * B i j)

/-- reconstruct every output entry from the `t` products. -/
noncomputable def BilinearEvaluate {h t : ℕ}
    (alg : FastMatrixProductBilinearAlgorithm h t)
    (A B : Matrix (Fin h) (Fin h) ℝ) : Matrix (Fin h) (Fin h) ℝ :=
  fun i j ↦ ∑ k : Fin t, alg.W i j k * BilinearProduct alg A B k

/-- The source phrase "algorithm for multiplying" means that the fixed tensor
data reconstruct matrix multiplication for every pair of inputs. -/
def FastMatrixProductBilinearAlgorithm.IsCorrect {h t : ℕ}
    (alg : FastMatrixProductBilinearAlgorithm h t) : Prop :=
  ∀ A B : Matrix (Fin h) (Fin h) ℝ,
    BilinearEvaluate alg A B = A * B

/-- The result is the executable product formula, exposed separately for
source-facing use. -/
theorem bilinearProduct_eq_product_of_weighted_sums {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t)
    (A B : Matrix (Fin h) (Fin h) ℝ) (k : Fin t) :
    BilinearProduct alg A B k =
      (∑ i : Fin h, ∑ j : Fin h, alg.U k i j * A i j) *
        (∑ i : Fin h, ∑ j : Fin h, alg.V k i j * B i j) := rfl

/-- entrywise. -/
theorem fastMatrixProduct {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t)
    (A B : Matrix (Fin h) (Fin h) ℝ) (i j : Fin h) :
    BilinearEvaluate alg A B i j =
      ∑ k : Fin t, alg.W i j k * BilinearProduct alg A B k := rfl

/-- One-level exact reconstruction for tensors satisfying the defining
correctness condition of a bilinear multiplication algorithm. -/
theorem bilinearEvaluate_correct {h t : ℕ}
    (alg : FastMatrixProductBilinearAlgorithm h t) (halg : alg.IsCorrect)
    (A B : Matrix (Fin h) (Fin h) ℝ) :
    BilinearEvaluate alg A B = A * B :=
  halg A B

/-! Miller's and Bini--Lotti's are cited results whose
rounded arithmetic graphs are not supplied in. This foundation
does not manufacture target-bearing witnesses; the literal rounded circuits
and their error inductions are provided downstream in the related development
and the related development. -/

end BilinearAlgorithm

end NumStability
