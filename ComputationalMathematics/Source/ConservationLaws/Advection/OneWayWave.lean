/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAdvection

/-!
# One Way Wave



-/

namespace NumStability

/-- the one-way wave equation `w_t + c w_x = 0` at `(x, t)`.

The source's right-going interpretation assumes `0 < c`; that assumption is
made explicit by the theorem below rather than built into the residual.
-/
abbrev oneWayWaveAt
    (w : ℝ → ℝ → ℝ) (c x t : ℝ) : Prop :=
  IsLinearAdvectionSolutionAt w c x t

/-- A positive-speed translated profile moves to larger spatial coordinates
at every positive time while retaining its value. -/
theorem profileMovesRight
    (profile : ℝ → ℝ) (c x t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    x < x + c * t ∧ travelingWave profile c (x + c * t) t = profile x := by
  constructor
  · exact lt_add_of_pos_right x (mul_pos hc ht)
  · exact travelingWave_at_translated_point profile c x t

/-- A differentiable translated profile solves. With the
source assumption `0 < c`, the profile value initially at `x` moves to the
strictly larger coordinate `x + c t` at every positive time. -/
theorem positiveSpeedOneWayWave
    {profile : ℝ → ℝ} {profile' : ℝ} (c x t : ℝ)
    (hc : 0 < c) (ht : 0 < t)
    (hprofile : HasDerivAt profile profile' (x - c * t)) :
    oneWayWaveAt
        (travelingWave profile c) c x t ∧
      x < x + c * t ∧
        travelingWave profile c (x + c * t) t = profile x := by
  constructor
  · exact travelingWave_isLinearAdvectionSolutionAt c x t hprofile
  · exact profileMovesRight profile c x t hc ht

end NumStability
