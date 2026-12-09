/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.SectionMassUnitsModel

/-!
# Proof-free unit-aware target for
-/

namespace NumStability.ConservationLaws

/-- The unit-aware fixed-time section-mass interpretation of. -/
def sectionMassFromLinearDensityTarget : Prop :=
  ∀ (q : ℝ → ℝ → LinearMassDensity) (x₁ x₂ t : ℝ),
    x₁ < x₂ →
    IntervalIntegrable (fun x ↦ linearMassDensityValue (q x t))
      MeasureTheory.volume x₁ x₂ →
    sectionMassFromLinearDensity q x₁ x₂ t =
      TracerMass.ofReal (∫ x in x₁..x₂, linearMassDensityValue (q x t))

end NumStability.ConservationLaws
