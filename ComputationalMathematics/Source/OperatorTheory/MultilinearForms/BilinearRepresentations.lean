/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.BilinearRepresentations
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorFormsSpec

/-! # Bilinear Representations -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u

namespace NumStability.OperatorTheory

theorem orthonormalBilinearVectorRepresentation :
    Specifications.orthonormalBilinearVectorRepresentation.{u} := by
  intro H _ _ _ n e
  constructor
  · intro B
    obtain ⟨x, hx, huniq⟩ := existsUnique_bilinear_orthonormal_representation e B
    refine ⟨x, ?_, ?_⟩
    · intro u v
      simpa using congrArg star (hx u v)
    · intro y hy
      apply huniq y
      intro u v
      simpa using congrArg star (hy u v)
  · intro x
    let B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
      ∑ j, LinearMap.BilinForm.linMulLin
        (innerSL ℂ (e j)).toLinearMap (innerSL ℂ (x j)).toLinearMap
    have hB (u v : H) : B u v = ∑ j, inner ℂ (e j) u * inner ℂ (x j) v := by
      simp [B]
    exact ⟨hB, fun u v => by simp⟩

end NumStability.OperatorTheory
