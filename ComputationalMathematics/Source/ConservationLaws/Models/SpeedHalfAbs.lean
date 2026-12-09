/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.WaveSpeedParts
import Mathlib.Tactic.Ring

/-!
# Signed speeds by absolute value
-/

namespace NumStability

/-- the max/min speed split equals the half-sum and
half-difference of speed and absolute speed. -/
theorem speedHalfAbs (speed : ℝ) :
    positiveVelocity speed = (speed + |speed|) / 2 ∧
      negativeVelocity speed = (speed - |speed|) / 2 := by
  by_cases h : 0 ≤ speed
  · rw [positiveVelocity, negativeVelocity,
      max_eq_left h, min_eq_right h, abs_of_nonneg h]
    constructor <;> ring
  · have hn : speed ≤ 0 := le_of_lt (lt_of_not_ge h)
    rw [positiveVelocity, negativeVelocity,
      max_eq_right hn, min_eq_left hn, abs_of_nonpos hn]
    constructor <;> ring

end NumStability
