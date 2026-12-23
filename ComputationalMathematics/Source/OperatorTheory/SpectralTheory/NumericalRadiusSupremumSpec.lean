/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.NumericalRange
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NumericalRadiusSpec

/-! # Numerical Radius Supremum specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Numerical radius computed by taking the supremum of absolute quadratic evaluations on the unit sphere. -/
def numericalRadiusSupremum : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : H →ₗ[ℂ] H) (r : ℝ),
    IsLUB ((fun z : ℂ => ‖z‖) '' A.numericalRange) r ↔
      (∃ x : H, ‖x‖ = 1) ∧ r = numericalRadius A

end NumStability.OperatorTheory.Specifications
