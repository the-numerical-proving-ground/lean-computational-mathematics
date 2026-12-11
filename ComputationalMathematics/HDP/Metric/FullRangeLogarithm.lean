import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# The fractional-power endpoint and the full JL logarithmic factor

The exact lower endpoint, including the minimum of the number of points and
ambient dimension, yields the logarithmic margin used in the two-net count.
No upper distortion cutoff or replacement by a fixed power of N is assumed.
This is scalar source-free mathematics, not a JL dimension lower bound.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.HDP.Metric.FullRangeLogarithm

/-- Squaring the genuine positive-radius endpoint and taking base-two logs
retains the small but positive fractional-power margin. -/
theorem logb_growth_of_power_div_sqrt_lt {L R N η : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRN : R ≤ N)
    (hη : L ^ (5001 / 10000 : ℝ) / Real.sqrt R < η) :
    (5001 / 5000 : ℝ) * Real.logb 2 L < Real.logb 2 (η ^ 2 * N) := by
  have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hp : 0 < L ^ (5001 / 10000 : ℝ) := Real.rpow_pos_of_pos hL _
  have hηpos : 0 < η := lt_trans (div_pos hp hsqrt) hη
  have hmul : L ^ (5001 / 10000 : ℝ) < η * Real.sqrt R :=
    (div_lt_iff₀ hsqrt).mp hη
  have hsq : (L ^ (5001 / 10000 : ℝ)) ^ 2 < η ^ 2 * R := by
    have h := (sq_lt_sq₀ hp.le (mul_nonneg hηpos.le hsqrt.le)).mpr hmul
    simpa only [mul_pow, Real.sq_sqrt hR.le] using h
  have hpower : L ^ (5001 / 5000 : ℝ) = (L ^ (5001 / 10000 : ℝ)) ^ 2 := by
    calc
      L ^ (5001 / 5000 : ℝ) = L ^ ((5001 / 10000 : ℝ) * (2 : ℕ)) :=
        congrArg (fun q : ℝ => L ^ q) (by norm_num)
      _ = (L ^ (5001 / 10000 : ℝ)) ^ 2 := Real.rpow_mul_natCast hL.le _ 2
  have hlarge : L ^ (5001 / 5000 : ℝ) < η ^ 2 * N := by
    rw [hpower]
    exact hsq.trans_le (mul_le_mul_of_nonneg_left hRN (sq_nonneg η))
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos hL (5001 / 5000 : ℝ)) hlarge
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hL] at hlog

/-- The full lower endpoint gives a logarithmic difference at least a fixed
positive fraction of log₂(η²N), without losing the log₂(η²N) factor. -/
theorem logb_difference_of_power_div_sqrt_lt {L R N η : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRN : R ≤ N)
    (hη : L ^ (5001 / 10000 : ℝ) / Real.sqrt R < η) :
    Real.logb 2 (η ^ 2 * N) / 5001 <
      Real.logb 2 (η ^ 2 * N) - Real.logb 2 L := by
  have h := logb_growth_of_power_div_sqrt_lt hL hR hRN hη
  linarith

/-- Actual natural number point-count and ambient-dimension endpoint, with
all N,d≥2 retained and the exact minimum in the square-root denominator. -/
theorem full_range_logarithmic_margin {N d : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hd : 2 ≤ d)
    (hη : (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
      Real.sqrt (min (N : ℝ) (d : ℝ)) < η) :
    Real.logb 2 (η ^ 2 * (N : ℝ)) / 5001 <
      Real.logb 2 (η ^ 2 * (N : ℝ)) - Real.logb 2 (Real.logb 2 (N : ℝ)) := by
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hdreal : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply logb_difference_of_power_div_sqrt_lt
    (Real.logb_pos (by norm_num : (1 : ℝ) < 2) hNreal)
    (lt_min (lt_trans zero_lt_one hNreal) hdreal) (min_le_left _ _) hη

end NumStability.HDP.Metric.FullRangeLogarithm
