/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.TracerMassModel

/-!
# The defining proposition for the segment tracer mass

This statement specifies the physical model and the admissible integral domain
for the equation,. It is a definition
correspondence, with no temporal conservation conclusion.
-/

namespace NumStability.ConservationLaws

/--  on its explicit physical model domain. -/
def massDefinitionTarget : Prop :=
  ∀ (volumetricDensity : ℝ → ℝ → ℝ) (area : ℝ → ℝ) (a b t : ℝ)
    (h : AdmissibleSegment volumetricDensity area a b t),
    physicalSectionMass volumetricDensity area a b t h =
      ∫ x in a..b, linearDensity volumetricDensity area x t

end NumStability.ConservationLaws
