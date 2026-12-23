/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.NumericalRange
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Numerical Range Definition specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Numerical range expressed as the image of the unit sphere. -/
def numericalRangeDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : H →ₗ[ℂ] H) (z : ℂ),
    z ∈ A.numericalRange ↔ ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)

end NumStability.OperatorTheory.Specifications
