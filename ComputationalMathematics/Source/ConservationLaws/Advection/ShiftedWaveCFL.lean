/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.ModifiedUpwind
import Mathlib.Tactic.Linarith

/-!
# CFL domain for the two-cell method

After cancellation, depends on the two cells one and two places
left. The exact positive-advection backtrace of the target cell lies
inside this numerical dependence interval exactly for Courant numbers
between one and two.
-/

namespace NumStability

/-- The actual stencil of the relation omits the current cell value. -/
theorem independent_current
    (speed timeStep cellWidth priorLeft left current₁ current₂ : ℝ)
    (hspeed : 0 < speed) (hwidth : cellWidth ≠ 0) :
    modifiedUpwindStep speed timeStep cellWidth
        priorLeft left current₁ =
      modifiedUpwindStep speed timeStep cellWidth
        priorLeft left current₂ := by
  rw [modifiedUpwind speed timeStep cellWidth
    priorLeft left current₁ hspeed hwidth,
    modifiedUpwind speed timeStep cellWidth
      priorLeft left current₂ hspeed hwidth]

/-- For a unit-width target cell, its exact backtraced interval is
`[-courant, 1-courant]`. The two influencing old cells cover `[-2,0]`. -/
def IsTwoCellCFL (courant : ℝ) : Prop :=
  Set.Icc (-courant) (1 - courant) ⊆ Set.Icc (-2 : ℝ) 0

/-- the exact backtraced cell fits in the actual
two-cell numerical stencil precisely for Courant numbers in `[1,2]`. -/
theorem shiftedWaveCFLCfl (courant : ℝ) :
    IsTwoCellCFL courant ↔
      1 ≤ courant ∧ courant ≤ 2 := by
  unfold IsTwoCellCFL
  constructor
  · intro h
    have hleft : -courant ∈ Set.Icc (-courant) (1 - courant) := by
      simp
    have hright : 1 - courant ∈ Set.Icc (-courant) (1 - courant) := by
      simp
    have hl := h hleft
    have hr := h hright
    simp only [Set.mem_Icc] at hl hr
    constructor <;> linarith
  · rintro ⟨hlower, hupper⟩ x hx
    simp only [Set.mem_Icc] at hx ⊢
    constructor <;> linarith

end NumStability
