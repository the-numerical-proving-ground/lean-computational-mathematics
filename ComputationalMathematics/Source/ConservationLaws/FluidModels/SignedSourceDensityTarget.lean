/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.SignedSourceDensityModel

/-!
# Signed source-density target

Proof-free target for the signed source-density definition in.
-/

namespace NumStability.ConservationLaws

/-- Every negative value of a signed local source density represents a sink. -/
def signedSourceDensityTarget : Prop :=
  ∀ (sourceDensity : SignedSourceDensity) (state : LinearMassDensity)
    (position time : ℝ),
    sourceDensity.value state position time < 0 →
      IsSinkAt sourceDensity state position time

end NumStability.ConservationLaws
