/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Basic.Real.Basic

/-!
# Acoustic pressure perturbation from elastic normal stress

The sign convention in identifies a compressive
(negative) normal stress with a positive acoustic pressure perturbation.
-/

namespace NumStability.ConservationLaws

/-- The acoustic pressure perturbation identified with normal elastic stress. -/
def acousticPressureFromNormalStress
    (normalStress : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -normalStress x t

end NumStability.ConservationLaws
