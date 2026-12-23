/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.SingularValueNorm
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NormSingularSpec

/-! # Norm Singular -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem normSingularDefinedDomain : Specifications.normSingularDefinedDomain.{u} := by
  intro H _ _ _ A
  refine ⟨NumStability.norm_toContinuousLinearMap_eq_sqrt_norm_adjoint_comp_self A,
    fun i hi => NumStability.norm_toContinuousLinearMap_eq_first_singularValue A i hi, ?_⟩
  intro hzero
  let : Subsingleton H := Module.finrank_zero_iff.mp hzero
  have hA : A.toContinuousLinearMap = 0 := Subsingleton.elim _ _
  rw [hA, norm_zero]

end NumStability.OperatorTheory
