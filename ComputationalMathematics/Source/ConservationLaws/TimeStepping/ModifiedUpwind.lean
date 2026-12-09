/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Modified upwind method

the result presents two algebraic forms of a positive-speed, two-cell
method. The wave interpretation requested in part (a) is a separate task.
-/

namespace NumStability

/-- The first displayed update form in the relation. -/
noncomputable def modifiedUpwindStep
    (speed timeStep cellWidth priorLeft left current : ℝ) : ℝ :=
  current - (current - left) -
    ((speed * timeStep - cellWidth) / cellWidth) * (left - priorLeft)

/-- the first update form equals the displayed
left-state-plus-correction form when the cell width is nonzero. -/
theorem modifiedUpwind
    (speed timeStep cellWidth priorLeft left current : ℝ)
    (_hspeed : 0 < speed)
    (hwidth : cellWidth ≠ 0) :
    modifiedUpwindStep speed timeStep cellWidth priorLeft left current =
      left - (speed * timeStep / cellWidth - 1) * (left - priorLeft) := by
  unfold modifiedUpwindStep
  field_simp [hwidth]
  ring

end NumStability
