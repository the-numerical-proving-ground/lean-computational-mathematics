/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.TracerMassModel

/-!
# Volumetric and linear tracer density in

The paragraph preceding, defines linear
tracer density by multiplying volumetric tracer density by pipe area.
-/

namespace NumStability.ConservationLaws

/-- The density conversion on nonnegative physical input data. -/
def densityDefinitionTarget : Prop :=
  ∀ (volumetricDensity : ℝ → ℝ → ℝ) (area : ℝ → ℝ) (x t : ℝ),
    0 ≤ volumetricDensity x t → 0 ≤ area x →
      linearDensity volumetricDensity area x t = volumetricDensity x t * area x

end NumStability.ConservationLaws
