import ComputationalMathematics.HDP.Metric.FullRangeLogarithm

/-!
# Actual logarithmic parameter bounds from the full JL endpoint

The fractional-power bound and a small absolute distortion imply
the numerical hypotheses for the actual floored anchor and data budgets.
Large point counts are conclusions; no dimensions or endpoint cases are removed.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.HDP.Metric.RoundedParameterLogarithms

private theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- A quantitative logarithm bound in the range forced by small distortion. -/
theorem point_log_le_count_div_eight {N : ℝ} (hN : 1024 ≤ N) :
    Real.logb 2 N ≤ N / 8 := by
  have hNpos : 0 < N := by linarith only [hN]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith only [h]
  have hroot : 32 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hN
    norm_num at h
    exact h
  have hlog := Real.log_le_rpow_div hNpos.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at hlog
  have hprod := mul_le_mul_of_nonneg_left hlog2half
    (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt N)
  have hLroot : Real.logb 2 N ≤ 4 * Real.sqrt N := by
    rw [Real.logb, div_le_iff₀ hlog2]
    nlinarith only [hlog, hprod]
  have hpoly : 0 ≤ Real.sqrt N * (Real.sqrt N - 32) :=
    mul_nonneg (Real.sqrt_nonneg N) (sub_nonneg.mpr hroot)
  have hrootN : 4 * Real.sqrt N ≤ N / 8 := by
    nlinarith only [hpoly, Real.sq_sqrt hNpos.le]
  exact hLroot.trans hrootN

/-- The same actual anchor logarithm is positive, bounded by the point
logarithm, and leaves room for the floored anchor budget. -/
theorem anchor_log_bounds {N η : ℝ} (hN : 0 < N) (hη : 0 < η)
    (hη32 : η ≤ 1 / 32) (hprod : 1 < η ^ 2 * N) :
    1024 < N ∧ 1 ≤ Real.logb 2 (1 + 4 / η) ∧
      Real.logb 2 (1 + 4 / η) ≤ Real.logb 2 N ∧
      2 ≤ N / (4 * Real.logb 2 (1 + 4 / η)) := by
  have hsq := (sq_le_sq₀ hη.le (by norm_num : (0 : ℝ) ≤ 1 / 32)).mpr hη32
  have hsqN := mul_le_mul_of_nonneg_right hsq hN.le
  have hNbig : 1024 < N := by nlinarith only [hprod, hsqN]
  have hN64 : (2 : ℝ) ^ 6 < N := by norm_num; linarith only [hNbig]
  have hLsix : 6 < Real.logb 2 N := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (pow_pos (by norm_num : (0 : ℝ) < 2) 6) hN64
    simpa only [logb_two_pow, Nat.cast_ofNat] using h
  have hdiv1 : 1 ≤ 4 / η := (le_div_iff₀ hη).mpr (by linarith only [hη32])
  have hAone : 1 ≤ Real.logb 2 (1 + 4 / η) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 1 + 4 / η by linarith only [hdiv1])
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have harg : 1 + 4 / η ≤ 8 / η := by
    calc
      1 + 4 / η = (η + 4) / η := by rw [add_div, div_self hη.ne']
      _ ≤ 8 / η := div_le_div_of_nonneg_right (by linarith only [hη32]) hη.le
  have hAupper := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 1 + 4 / η) harg
  have h8 : Real.logb 2 (8 : ℝ) = 3 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num, Nat.cast_ofNat] using logb_two_pow 3
  rw [Real.logb_div (by norm_num : (8 : ℝ) ≠ 0) hη.ne', h8] at hAupper
  have hlogprod := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hprod
  rw [Real.logb_mul (pow_ne_zero _ hη.ne') hN.ne', Real.logb_pow] at hlogprod
  have hAL : Real.logb 2 (1 + 4 / η) ≤ Real.logb 2 N := by
    norm_num only [Nat.cast_ofNat] at hlogprod
    linarith only [hAupper, hlogprod, hLsix]
  have hLN := point_log_le_count_div_eight hNbig.le
  have hratio : 2 ≤ N / (4 * Real.logb 2 (1 + 4 / η)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4)
      (lt_of_lt_of_le zero_lt_one hAone))).mpr
    linarith only [hAL, hLN]
  exact ⟨hNbig, hAone, hAL, hratio⟩

/-- The original lower endpoint supplies the strict second-moment/count
inequality needed above, without replacing it by a power-of-N restriction. -/
theorem endpoint_implies_point_log_lt_eta_sq_count {N d : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hd : 2 ≤ d) (hη : 0 < η)
    (hlower : (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
      Real.sqrt (min (N : ℝ) (d : ℝ)) < η) :
    Real.logb 2 (N : ℝ) < η ^ 2 * (N : ℝ) := by
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith only [hNreal]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hLone : 1 ≤ Real.logb 2 (N : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hNreal
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hLpos := lt_of_lt_of_le zero_lt_one hLone
  have hlogL : 0 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
    Real.logb_nonneg (by norm_num) hLone
  have hgrowth := FullRangeLogarithm.logb_growth_of_power_div_sqrt_lt hLpos
    (lt_min hNpos hdpos) (min_le_left _ _) hlower
  have h := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    hLpos (mul_pos (sq_pos_of_pos hη) hNpos)).mp
    (show Real.logb 2 (Real.logb 2 (N : ℝ)) < Real.logb 2 (η ^ 2 * (N : ℝ)) by
      linarith only [hgrowth, hlogL])
  exact h

end NumStability.HDP.Metric.RoundedParameterLogarithms
