/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.CoordinateChangeSpec

/-! # Coordinate Change -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem orthonormalCoordinateChange : Specifications.orthonormalCoordinateChange.{u} := by
  classical
  intro H _ _ _ n E
  have hMatrix (F G : OrthonormalBasis (Fin n) ℂ H) :
      (fun i j => inner ℂ (F i) (G j)) = F.toBasis.toMatrix G := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, F.coe_toBasis_repr_apply,
      F.repr_apply_apply]
  have htransition (F G : OrthonormalBasis (Fin n) ℂ H) (z : H) :
      (fun i => F.repr z i) =
        Matrix.mulVec (fun i j => inner ℂ (F i) (G j)) (fun j => G.repr z j) := by
    rw [hMatrix F G]
    simpa only [F.coe_toBasis_repr_apply, G.coe_toBasis_repr_apply] using!
      (Module.Basis.toMatrix_mulVec_repr G.toBasis F.toBasis z).symm
  constructor
  · intro k X
    exact ⟨fun j i => E.repr_apply_apply (X j) i,
      fun j => (E.sum_repr' (X j)).symm⟩
  · intro X
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simpa only [Matrix.conjTranspose_apply, Complex.star_def] using
        (inner_conj_symm (𝕜 := ℂ) (X i) (E j)).symm
    · rw [hMatrix E X]
      exact E.toMatrix_orthonormalBasis_conjTranspose_mul_self X
    · rw [hMatrix E X]
      exact E.toMatrix_orthonormalBasis_self_mul_conjTranspose X
    · intro z
      exact ⟨fun i => E.repr_apply_apply z i, fun j => X.repr_apply_apply z j,
        (E.sum_repr z).symm, (X.sum_repr z).symm,
        htransition E X z, htransition X E z⟩

end NumStability.OperatorTheory
