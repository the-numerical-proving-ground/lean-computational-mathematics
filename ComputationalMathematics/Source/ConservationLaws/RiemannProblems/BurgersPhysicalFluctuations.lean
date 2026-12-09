/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersPhysicalFluctuationsTarget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical Burgers fluctuations for every pair of states

The signed fan integrals and shock contributions agree with the physical
fluctuations of the existing selected Burgers solution. The strict transonic
case uses the exact scalar entropy correction, rather than an
expansion shock. The last identity is the per-cell conservative algebra;
assembled-grid REA realization retains its separate CFL hypotheses.
-/

namespace NumStability

private theorem integral_negative_part (a b : ℝ) :
    (∫ v in a..b, min 0 v) = (min 0 b) ^ 2 / 2 - (min 0 a) ^ 2 / 2 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_sq_min_zero_div_two x)
    ((continuous_const.min continuous_id).intervalIntegrable a b)

private theorem integral_positive_part (a b : ℝ) :
    (∫ v in a..b, max 0 v) = (max 0 b) ^ 2 / 2 - (max 0 a) ^ 2 / 2 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_sq_max_zero_div_two x)
    ((continuous_const.max continuous_id).intervalIntegrable a b)

/-- The independent directional fan/shock contributions equal the physical
flux differences of the actual selected zero-ray state, for all real pairs. -/
theorem burgersFanShockContribution_eq_physical (left right : ℝ) :
    burgersFanShockMinusContribution left right =
        burgersPhysicalMinusFluctuation left right ∧
      burgersFanShockPlusContribution left right =
        burgersPhysicalPlusFluctuation left right := by
  simp only [burgersFanShockMinusContribution,
    burgersFanShockPlusContribution, integral_negative_part,
    integral_positive_part, burgersPhysicalMinusFluctuation,
    burgersPhysicalPlusFluctuation, burgersPhysicalInterfaceFlux,
    burgersSelectedInterfaceState, burgersRarefactionProfile]
  by_cases horder : left ≤ right
  · simp only [ite_eq_left horder]
    by_cases hl : 0 ≤ left
    · have hr : 0 ≤ right := hl.trans horder
      simp only [min_eq_left hl, min_eq_left hr, max_eq_right hl, max_eq_right hr,
        max_eq_left hl]
      constructor <;> first | trivial | ring
    · by_cases hr : right ≤ 0
      · have hl' : left ≤ 0 := horder.trans hr
        simp only [min_eq_right hl', min_eq_right hr, max_eq_left hl',
          max_eq_left hr, max_eq_right horder]
        constructor <;> first | trivial | ring
      · have hl' : left ≤ 0 := le_of_not_ge hl
        have hr' : 0 ≤ right := le_of_not_ge hr
        simp only [min_eq_right hl', min_eq_left hr', max_eq_left hl',
          max_eq_right hr', max_eq_right hl']
        constructor <;> trivial
  · simp only [ite_eq_right horder]
    by_cases hs : 0 < (left + right) / 2
    · simp only [ite_eq_left hs, min_eq_left hs.le, max_eq_right hs.le]
      constructor <;> ring
    · have hs' : (left + right) / 2 ≤ 0 := le_of_not_gt hs
      simp only [ite_eq_right hs, min_eq_right hs', max_eq_left hs']
      constructor <;> ring

/-- Source applies outside the strict transonic fan; supplies
the exact replacement in that fan. Sonic endpoints and equal states remain included. -/
theorem burgersPhysicalFluctuations_entropy_rule (left right : ℝ) :
    (burgersPhysicalMinusFluctuation left right,
      burgersPhysicalPlusFluctuation left right) =
      if left < 0 ∧ 0 < right then (-(left ^ 2) / 2, right ^ 2 / 2)
      else (min 0 ((left + right) / 2) * (right - left),
        max 0 ((left + right) / 2) * (right - left)) := by
  obtain ⟨hminus, hplus⟩ := burgersFanShockContribution_eq_physical left right
  rw [← hminus, ← hplus]
  simp only [burgersFanShockMinusContribution,
    burgersFanShockPlusContribution, integral_negative_part, integral_positive_part]
  by_cases hsonic : left < 0 ∧ 0 < right
  · have horder : left ≤ right := hsonic.1.le.trans hsonic.2.le
    simp [horder, hsonic, min_eq_right hsonic.1.le, min_eq_left hsonic.2.le,
      max_eq_left hsonic.1.le, max_eq_right hsonic.2.le]
    ring
  · simp only [ite_eq_right hsonic]
    by_cases horder : left ≤ right
    · simp only [ite_eq_left horder]
      by_cases hl : 0 ≤ left
      · have hr : 0 ≤ right := hl.trans horder
        have hs : 0 ≤ (left + right) / 2 := by linarith
        simp only [min_eq_left hl, min_eq_left hr, max_eq_right hl, max_eq_right hr,
          min_eq_left hs, max_eq_right hs]
        apply Prod.ext <;> dsimp <;> ring
      · have hr : right ≤ 0 := by
          by_contra hn
          exact hsonic ⟨lt_of_not_ge hl, lt_of_not_ge hn⟩
        have hl' : left ≤ 0 := horder.trans hr
        have hs : (left + right) / 2 ≤ 0 := by linarith
        simp only [min_eq_right hl', min_eq_right hr, max_eq_left hl', max_eq_left hr,
          min_eq_right hs, max_eq_left hs]
        apply Prod.ext <;> dsimp <;> ring
    · simp [horder]

/-- The isolated actual interface flux is constant at almost every time in
the positive-duration interval; the initial endpoint contributes no mass. -/
theorem burgersPhysicalInterfaceFlux_timeAverage
    (left right duration : ℝ) (hduration : 0 < duration) :
    (∫ time in (0 : ℝ)..duration,
      (burgersSelectedField left right 0 time) ^ 2 / 2) / duration =
        burgersPhysicalInterfaceFlux left right := by
  have hintegral :
      (∫ time in (0 : ℝ)..duration,
        (burgersSelectedField left right 0 time) ^ 2 / 2) =
      ∫ _time in (0 : ℝ)..duration,
        burgersPhysicalInterfaceFlux left right := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with time htime
    have ht : 0 < time ∧ time ≤ duration := by
      simpa only [Set.uIoc_of_le hduration.le, Set.mem_Ioc] using htime
    rw [burgersSelectedField_interface left right time ht.1]
    rfl
  rw [hintegral, intervalIntegral.integral_const]
  simp [smul_eq_mul, hduration.ne']

/-- The actual stationary shock has a common flux for either endpoint
representative, and both physical fluctuations vanish. -/
theorem burgersPhysicalFluctuations_stationary
    (left right : ℝ) (horder : right < left) (hstationary : left + right = 0)
    (representative : ℝ) (hrep : representative = left ∨ representative = right) :
    representative ^ 2 / 2 = burgersPhysicalInterfaceFlux left right ∧
      burgersPhysicalMinusFluctuation left right = 0 ∧
      burgersPhysicalPlusFluctuation left right = 0 := by
  have hflux : burgersPhysicalInterfaceFlux left right = right ^ 2 / 2 := by
    simp [burgersPhysicalInterfaceFlux, burgersSelectedInterfaceState,
      not_le.mpr horder, hstationary]
  have hsquare : left ^ 2 = right ^ 2 := by
    have hl : left = -right := by linarith
    rw [hl, neg_sq]
  refine ⟨?_, ?_, ?_⟩
  · rcases hrep with rfl | rfl <;> simp [hflux, hsquare]
  · simp [burgersPhysicalMinusFluctuation, hflux, hsquare]
  · simp [burgersPhysicalPlusFluctuation, hflux]

/-- The exact frozen all-state physical-fluctuation contract. -/
theorem burgersPhysicalFluctuations :
    BurgersPhysicalFluctuationsSpecification := by
  constructor
  · intro left right
    obtain ⟨hminus, hplus⟩ := burgersFanShockContribution_eq_physical left right
    refine ⟨burgersSelectedField_interface left right,
      burgersPhysicalInterfaceFlux_timeAverage left right,
      burgersSelectedInterfaceFlux_eq_max left right,
      hminus, hplus, burgersPhysicalFluctuations_entropy_rule left right,
      ?_, ?_, ?_, burgersPhysicalFluctuations_stationary left right⟩
    all_goals
      simp only [burgersPhysicalMinusFluctuation,
        burgersPhysicalPlusFluctuation]
      ring
  · intro left center right timeStep cellWidth _htime _hwidth
    simp only [burgersPhysicalFluctuationUpdate,
      burgersPhysicalMinusFluctuation, burgersPhysicalPlusFluctuation]
    ring

end NumStability
