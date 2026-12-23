/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.SvdPolarSpec

/-! # Singular Vectors -/

set_option autoImplicit false
open scoped Matrix
universe u

namespace NumStability.OperatorTheory

theorem singularVectorsFromOrderedDecomposition :
    Specifications.singularVectorsFromOrderedDecomposition.{u} := by
  classical
  intro H _ _ _ A
  dsimp only
  intro w q hdecomp
  let e := stdOrthonormalBasis ℂ H
  let s := linearMapSingularValue A
  have hmat : LinearMap.toMatrix q.toBasis w.toBasis A =
      Matrix.diagonal (fun i => (s i : ℂ)) := by
    change (LinearMap.toMatrix w.toBasis e.toBasis LinearMap.id)ᴴ *
      LinearMap.toMatrix e.toBasis e.toBasis A *
      LinearMap.toMatrix q.toBasis e.toBasis LinearMap.id = _ at hdecomp
    rw [← LinearMap.toMatrix_adjoint w e,
      ← LinearMap.toMatrix_comp e.toBasis e.toBasis w.toBasis,
      ← LinearMap.toMatrix_comp q.toBasis e.toBasis w.toBasis] at hdecomp
    simpa only [LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.comp_id] using hdecomp
  have hAq (i : Fin (Module.finrank ℂ H)) : A (q i) = (s i : ℂ) • w i := by
    calc
      A (q i) = Matrix.toLin q.toBasis w.toBasis
          (Matrix.diagonal (fun j => (s j : ℂ))) (q.toBasis i) := by
        rw [← hmat, Matrix.toLin_toMatrix]
        rfl
      _ = (s i : ℂ) • w i := by
        rw [Matrix.toLin_self]
        simp [Matrix.diagonal_apply]
  have hadjmat : LinearMap.toMatrix w.toBasis q.toBasis (LinearMap.adjoint A) =
      Matrix.diagonal (fun i => (s i : ℂ)) := by
    rw [LinearMap.toMatrix_adjoint q w, hmat]
    simp
  have hAw (i : Fin (Module.finrank ℂ H)) :
      LinearMap.adjoint A (w i) = (s i : ℂ) • q i := by
    calc
      LinearMap.adjoint A (w i) = Matrix.toLin w.toBasis q.toBasis
          (Matrix.diagonal (fun j => (s j : ℂ))) (w.toBasis i) := by
        rw [← hadjmat, Matrix.toLin_toMatrix]
        rfl
      _ = (s i : ℂ) • q i := by
        rw [Matrix.toLin_self]
        simp [Matrix.diagonal_apply]
  intro i
  refine ⟨⟨q.orthonormal.ne_zero i, q.norm_eq_one i, ?_⟩,
    ⟨w.orthonormal.ne_zero i, w.norm_eq_one i, ?_⟩⟩
  · change LinearMap.adjoint A (A (q i)) = ((s i ^ 2 : ℝ) : ℂ) • q i
    rw [hAq, map_smul, hAw, smul_smul]
    norm_cast
    simp only [pow_two]
  · change A (LinearMap.adjoint A (w i)) = ((s i ^ 2 : ℝ) : ℂ) • w i
    rw [hAw, map_smul, hAq, smul_smul]
    norm_cast
    simp only [pow_two]

end NumStability.OperatorTheory
