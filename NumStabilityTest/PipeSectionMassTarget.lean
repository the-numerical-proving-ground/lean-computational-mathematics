/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.PipeSectionMass

/-!
# Statement audit target for

This proof-free proposition exposes the current notation correspondence for
independent source and effective-domain review. Its existence does not certify
that the correspondence captures the physical interpretation in the source.
-/

namespace NumStabilityTest

def independentPipeSectionMassTarget : Prop :=
  ∀ (q : ℝ → ℝ → ℝ) (x₁ x₂ t : ℝ),
    NumStability.sectionMass q x₁ x₂ t =
      ∫ x in x₁..x₂, q x t

end NumStabilityTest
