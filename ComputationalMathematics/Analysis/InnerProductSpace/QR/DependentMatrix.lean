/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.QR.DependentConstruction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dependent QR in matrix coordinates

For a noninvertible square matrix, the normalized Gram–Schmidt construction
on its actual columns gives a triangular factor with zero rows matching the
zero Gram–Schmidt columns. Completing the nonzero columns to a unitary matrix
preserves the original matrix product with that same triangular factor.
-/

set_option autoImplicit false
open scoped Matrix

namespace NumStability

set_option maxHeartbeats 400000 in
/-- The dependent QR construction on actual Euclidean columns, with literal
matrix products both before and after unitary completion. Any replacement of
the zero columns preserves the product with the original triangular factor. -/
theorem exists_matrix_qr_of_not_isUnit {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) 𝕜) (hX : ¬ IsUnit X) :
    let column : Matrix (Fin n) (Fin n) 𝕜 → Fin n → EuclideanSpace 𝕜 (Fin n) :=
      fun B j => WithLp.toLp 2 (B.col j)
    let dependent : Fin n → Prop :=
      fun j => column X j ∈ Submodule.span 𝕜 (column X '' Set.Iio j)
    let residual : Matrix (Fin n) (Fin n) 𝕜 → Fin n → EuclideanSpace 𝕜 (Fin n) :=
      fun B j => column X j -
        ∑ i ∈ Finset.Iio j, inner 𝕜 (column B i) (column X j) • column B i
    ∃ Q₀ R : Matrix (Fin n) (Fin n) 𝕜,
      (∃ j, column Q₀ j = 0) ∧
      (∀ j, (column Q₀ j = 0 ↔ dependent j) ∧
        (¬ dependent j →
          residual Q₀ j ≠ 0 ∧ column Q₀ j = (‖residual Q₀ j‖ : 𝕜)⁻¹ • residual Q₀ j)) ∧
      Orthonormal 𝕜 (fun j : {j : Fin n // column Q₀ j ≠ 0} => column Q₀ j.val) ∧
      (∀ j, Submodule.span 𝕜 (column Q₀ '' Set.Iic j) =
        Submodule.span 𝕜 (column X '' Set.Iic j)) ∧
      Matrix.BlockTriangular R id ∧
      (∀ i, column Q₀ i = 0 → ∀ j, R i j = 0) ∧
      X = Q₀ * R ∧
      (∃ Q : Matrix (Fin n) (Fin n) 𝕜,
        Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧
        (∀ i, column Q₀ i ≠ 0 → column Q i = column Q₀ i) ∧ X = Q * R) ∧
      (∀ Q : Matrix (Fin n) (Fin n) 𝕜,
        (∀ i, column Q₀ i ≠ 0 → column Q i = column Q₀ i) → X = Q * R) := by
  classical
  dsimp only
  let column : Matrix (Fin n) (Fin n) 𝕜 → Fin n → EuclideanSpace 𝕜 (Fin n) :=
    fun B j => WithLp.toLp 2 (B.col j)
  let matrixOf : (Fin n → EuclideanSpace 𝕜 (Fin n)) → Matrix (Fin n) (Fin n) 𝕜 :=
    fun Y i j => Y j i
  have hcolumn (Y : Fin n → EuclideanSpace 𝕜 (Fin n)) : column (matrixOf Y) = Y := by
    funext j
    rfl
  have hdep : ¬ LinearIndependent 𝕜 (column X) := by
    intro h
    let e := WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)
    exact hX (Matrix.linearIndependent_col_iff_isUnit.mp
      (h.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)))
  obtain ⟨Y₀, R, hz, hsteps, horth, hspans, htri, hrows, hinitial, hcomplete, _⟩ :=
    exists_qr_of_not_linearIndependent (𝕜 := 𝕜) (H := EuclideanSpace 𝕜 (Fin n))
      finrank_euclideanSpace_fin (column X) hdep
  have hproduct (Y : Fin n → EuclideanSpace 𝕜 (Fin n))
      (h : ∀ j, column X j = ∑ k, R k j • Y k) : X = matrixOf Y * R := by
    ext i j
    have hcoordinate := congrArg (EuclideanSpace.projₗ i) (h j)
    simpa [column, matrixOf, Matrix.mul_apply, mul_comm] using! hcoordinate
  have hunitary (Y : Fin n → EuclideanSpace 𝕜 (Fin n)) (hY : Orthonormal 𝕜 Y) :
      matrixOf Y ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simpa [matrixOf, Matrix.mul_apply, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm] using! (orthonormal_iff_ite.mp hY i j)
  change ∃ Q₀ R : Matrix (Fin n) (Fin n) 𝕜, _
  refine ⟨matrixOf Y₀, R, ?_⟩
  change (∃ j, column (matrixOf Y₀) j = 0) ∧ _
  simp only [hcolumn]
  refine ⟨hz, hsteps, horth, hspans, htri, hrows, hproduct Y₀ hinitial, ?_, ?_⟩
  · obtain ⟨Y, hY, hkeep, _, h⟩ := hcomplete
    exact ⟨matrixOf Y, hunitary Y hY, by simpa only [hcolumn] using! hkeep, hproduct Y h⟩
  · intro Q hkeep
    rw [hproduct Y₀ hinitial]
    ext i j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hzero : Y₀ k = 0
    · rw [hrows k hzero j, mul_zero, mul_zero]
    · rw [show matrixOf Y₀ i k = Q i k from
        (congrArg (EuclideanSpace.projₗ i) (hkeep k hzero)).symm]

end NumStability
