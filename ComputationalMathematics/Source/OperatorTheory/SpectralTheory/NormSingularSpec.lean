/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.AbsoluteValue
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # Norm Singular specification -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Relation between the largest singular value and the operator norm in positive dimension. -/
def normSingularDefinedDomain : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    ‖A.toContinuousLinearMap‖ =
        Real.sqrt ‖((LinearMap.adjoint A).comp A).toContinuousLinearMap‖ ∧
      (∀ i : Fin (Module.finrank ℂ H), i.val = 0 →
        ‖A.toContinuousLinearMap‖ = NumStability.linearMapSingularValue A i) ∧
      (Module.finrank ℂ H = 0 → ‖A.toContinuousLinearMap‖ = 0)

end NumStability.OperatorTheory.Specifications
