/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.PressureSlopeModel

/-!
# The pressure derivative assumption

The actual-derivative model condition is exactly the strict positivity
condition. Strict positivity of Mathlib's derivative
also rules out its zero value at a nondifferentiable point.
-/

namespace NumStability.ConservationLaws

/-- Actual positive pressure slopes express the printed derivative condition. -/
def pressureSlopeTarget : Prop :=
  ∀ pressureLaw : ℝ → ℝ,
    positivePressureSlope pressureLaw ↔
      ∀ density : ℝ, 0 < density → 0 < deriv pressureLaw density

end NumStability.ConservationLaws
