import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Explicit continuous heat multipliers for the energy resolvent

For positive time and positive resolvent parameter r, the actual multiplier
is exp(t-t/r), with continuous value zero on r<=0. At time zero it is one.
The explicit flat exponential gluing proves continuity in the parameter.
On [0,1] the multipliers form a nonnegative contraction semigroup and their
weighted error from one is at most t. The latter is the uniform estimate on
the genuine resolvent image needed for strong continuity. No spectral,
functional-calculus or heat-semigroup existence premise is supplied here.
-/
noncomputable section
set_option autoImplicit false
open Set
namespace NumStability.Analysis.InnerProductSpace.DirichletHeatMultiplier

/-- The literal resolvent heat multiplier, including time zero. -/
def multiplier (t r : ℝ) : ℝ :=
  if t = 0 then 1 else Real.exp t * expNegInvGlue (r / t)

/-- Time zero gives the actual identity multiplier. -/
theorem multiplier_zero_time (r : ℝ) : multiplier 0 r = 1 := by simp [multiplier]

/-- Every value is nonnegative, directly from the explicit gluing. -/
theorem multiplier_nonneg (t r : ℝ) : 0 ≤ multiplier t r := by
  unfold multiplier
  split_ifs
  · norm_num
  · exact mul_nonneg (Real.exp_pos t).le (expNegInvGlue.nonneg _)

/-- On the positive quadrant this is the genuine exponential formula. -/
theorem multiplier_of_pos {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    multiplier t r = Real.exp (t - t / r) := by
  rw [multiplier, ite_eq_right (ne_of_gt ht)]
  rw [expNegInvGlue, ite_eq_right (not_le.mpr (div_pos hr ht)), ← Real.exp_add]
  congr 1
  rw [inv_div]
  ring

/-- At positive time the nonpositive-parameter completion is exactly zero. -/
theorem multiplier_of_nonpos {t r : ℝ} (ht : 0 < t) (hr : r ≤ 0) :
    multiplier t r = 0 := by
  rw [multiplier, ite_eq_right (ne_of_gt ht),
    expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr ht.le), mul_zero]

/-- The genuine formula is continuous in the resolvent parameter, including zero. -/
theorem multiplier_continuous (t : ℝ) : Continuous (multiplier t) := by
  by_cases ht : t = 0
  · have he : multiplier t = fun _ : ℝ => (1 : ℝ) := by
      funext r
      rw [ht, multiplier_zero_time]
    rw [he]
    exact continuous_const
  · have he : multiplier t = fun r : ℝ => Real.exp t * expNegInvGlue (r / t) := by
      funext r
      simp only [multiplier, ite_eq_right ht]
    rw [he]
    exact continuous_const.mul
      ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const t))

/-- The explicit multiplier is at most one on the actual resolvent interval. -/
theorem multiplier_le_one {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ Icc (0 : ℝ) 1) :
    multiplier t r ≤ 1 := by
  by_cases ht0 : t = 0
  · simp [ht0, multiplier_zero_time]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hr0 : r ≤ 0
  · rw [multiplier_of_nonpos htp hr0]
    norm_num
  have hrp : 0 < r := lt_of_not_ge hr0
  rw [multiplier_of_pos htp hrp, Real.exp_le_one_iff]
  have htr : t ≤ t / r := (le_div_iff₀ hrp).mpr (mul_le_of_le_one_right ht hr.2)
  linarith

/-- The explicit multipliers obey the semigroup identity for all nonnegative times. -/
theorem multiplier_add {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    multiplier (s + t) r = multiplier s r * multiplier t r := by
  by_cases hs0 : s = 0
  · simp [hs0, multiplier_zero_time]
  by_cases ht0 : t = 0
  · simp [ht0, multiplier_zero_time]
  have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hr : 0 < r
  · rw [multiplier_of_pos (add_pos hsp htp) hr, multiplier_of_pos hsp hr,
      multiplier_of_pos htp hr, ← Real.exp_add]
    congr 1
    ring
  · rw [multiplier_of_nonpos (add_pos hsp htp) (le_of_not_gt hr),
      multiplier_of_nonpos hsp (le_of_not_gt hr), zero_mul]

/-- Parameter one, corresponding to a zero generator, is fixed. -/
theorem multiplier_one {t : ℝ} (ht : 0 ≤ t) : multiplier t 1 = 1 := by
  by_cases ht0 : t = 0
  · simp [ht0, multiplier_zero_time]
  rw [multiplier_of_pos (lt_of_le_of_ne ht (Ne.symm ht0)) (by norm_num : (0 : ℝ) < 1)]
  simp

/-- A uniform weighted estimate proves convergence on the resolvent image,
without assuming a spectral gap or excluding spectral parameter zero. -/
theorem weighted_error_le {t r : ℝ} (ht : 0 ≤ t) (hr : r ∈ Icc (0 : ℝ) 1) :
    r * |multiplier t r - 1| ≤ t := by
  by_cases ht0 : t = 0
  · simp [ht0, multiplier_zero_time]
  by_cases hr0 : r = 0
  · simp [hr0, ht]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hm := multiplier_le_one ht hr
  rw [multiplier_of_pos htp hrp] at hm ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr hm)]
  have he := Real.add_one_le_exp (t - t / r)
  have hbound : 1 - Real.exp (t - t / r) ≤ t / r - t := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbound hr.1
  have hcancel : r * (t / r) = t := by field_simp
  nlinarith [mul_nonneg hr.1 ht]

end NumStability.Analysis.InnerProductSpace.DirichletHeatMultiplier
