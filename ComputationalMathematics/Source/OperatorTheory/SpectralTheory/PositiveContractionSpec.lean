/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # Positive Contraction specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Order characterization of a positive contraction. -/
def positiveContraction : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    A.IsPositive →
      (‖A.toContinuousLinearMap‖ ≤ 1 ↔ A ≤ (LinearMap.id : H →ₗ[ℂ] H))

end NumStability.OperatorTheory.Specifications
