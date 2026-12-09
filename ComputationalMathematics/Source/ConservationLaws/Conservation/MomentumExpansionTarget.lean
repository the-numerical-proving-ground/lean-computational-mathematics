/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Basic.Real.Basic

/-!
# Momentum expansion about a constant background
-/

namespace NumStability.ConservationLaws

/-- The exact density--velocity product expansion preceding the momentum first
variation on. -/
def momentumExpansionTarget : Prop :=
  ∀ (densityBackground velocityBackground densityPerturbation velocityPerturbation : ℝ),
    (densityBackground + densityPerturbation) *
        (velocityBackground + velocityPerturbation) =
      densityBackground * velocityBackground +
        densityPerturbation * velocityBackground +
        densityBackground * velocityPerturbation +
        densityPerturbation * velocityPerturbation

end NumStability.ConservationLaws
