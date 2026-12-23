/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.SpectralRadius
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.NormalOperatorNormSpec

/-! # Normal Operator Norm -/

set_option autoImplicit false

namespace NumStability.OperatorTheory

open NumStability.OperatorNumericalRadius

theorem normalOperatorNorm.{u} : Specifications.normalOperatorNorm.{u} := by
  intro H _ _ _ A hA
  constructor
  · intro hdim
    let : Nontrivial H := Module.finrank_pos_iff.mp hdim
    rw [← eigenvalueRadius_eq_opNorm_of_normal A hA]
    refine ⟨eigenvalueRadius_mem A, ?_⟩
    rintro r ⟨μ, hμ, rfl⟩
    exact norm_eigenvalue_le_eigenvalueRadius A hμ
  · intro hdim
    let : Subsingleton H := Module.finrank_zero_iff.mp hdim
    constructor
    · have hzero : A.toContinuousLinearMap = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
    · intro μ hμ
      obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
      exact hx.2 (Subsingleton.elim x 0)

end NumStability.OperatorTheory
