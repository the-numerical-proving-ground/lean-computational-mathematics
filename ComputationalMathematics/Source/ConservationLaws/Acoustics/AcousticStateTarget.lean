/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAcoustics

/-!
# Pressure--velocity acoustic state notation
-/

namespace NumStability.ConservationLaws

/-- The post- acoustic state `q = (p,u)` has pressure first and velocity
second. -/
def acousticStateTarget : Prop :=
  ∀ (pressure velocity : ℝ → ℝ → ℝ) (x t : ℝ),
    linearAcousticsState pressure velocity x t = ![pressure x t, velocity x t]

end NumStability.ConservationLaws
