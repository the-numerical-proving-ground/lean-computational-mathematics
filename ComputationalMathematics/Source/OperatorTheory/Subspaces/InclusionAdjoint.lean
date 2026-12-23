/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.Subspaces.SumIsometry

/-! # Inclusion Adjoint -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem inclusionAdjoint : Specifications.inclusionAdjoint.{u} := by
  intro H _ _ _ M N hN
  dsimp only
  have hadj (K : Submodule ℂ H) :
      LinearMap.adjoint K.subtype = K.orthogonalProjectionOnto.toLinearMap := by
    symm
    apply (LinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_right y x
  obtain ⟨_, hiso, hsurj⟩ := sumIsometry H M N hN
  refine ⟨fun u => rfl, fun v => rfl, hadj M, hadj N, ?_, ?_, ?_, ?_, hiso, hsurj⟩
  · rw [hadj M]
    rfl
  · rw [hadj N]
    rfl
  · intro x
    rw [hadj M]
    rfl
  · intro x
    rw [hadj N]
    rfl

end NumStability.OperatorTheory
