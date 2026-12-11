/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Euclidean coordinate matrices of continuous bilinear forms

Expand a real continuous bilinear form in the standard Euclidean coordinates.
Positive semidefiniteness of its coordinate matrix minus a scalar identity
implies the corresponding intrinsic diagonal lower bound. Empty finite index
sets are included.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace NumStability.BilinearMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual standard-coordinate matrix of a continuous bilinear form. -/
def coordinateMatrix (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) : Matrix ι ι ℝ :=
  fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Expand the diagonal value in standard Euclidean coordinates. -/
theorem bilinear_eq_coordinate_sum (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    B v v = ∑ i, ∑ j, v i * coordinateMatrix B i j * v j := by
  have hv : (∑ i, v i • EuclideanSpace.single i 1) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun ι ℝ).sum_repr v
  calc
    B v v = B (∑ i, v i • EuclideanSpace.single i 1)
        (∑ j, v j • EuclideanSpace.single j 1) := by rw [hv]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, coordinateMatrix]
      rw [Finset.sum_comm]
      congr 1
      funext i
      congr 1
      funext j
      ring

/-- A matrix lower bound implies the corresponding intrinsic bilinear lower bound. -/
theorem diagonal_bound_of_matrix_posSemidef (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) (κ : ℝ)
    (hB : Matrix.PosSemidef (coordinateMatrix B - κ • (1 : Matrix ι ι ℝ))) (v : EuclideanSpace ℝ ι) :
    κ * ‖v‖ ^ 2 ≤ B v v := by
  have hp := hB.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  have hvv : (∑ i, v i * v i) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [pow_two]
  rw [bilinear_eq_coordinate_sum]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, star_trivial] at hp
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at hp
  rw [hvv] at hp
  have heq : (∑ x, ∑ i, v x * (coordinateMatrix B x i * v i)) =
      ∑ i, ∑ j, v i * coordinateMatrix B i j * v j := by
    congr 1
    funext i
    congr 1
    funext j
    ring
  rw [heq] at hp
  simpa only [smul_eq_mul] using (sub_nonneg.mp hp)

end NumStability.BilinearMatrix
