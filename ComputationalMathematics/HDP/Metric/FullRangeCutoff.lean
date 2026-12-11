import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Small absolute distortion cutoffs retain the full fractional-power endpoint

For any fixed threshold for log₂N, an absolute positive distortion cutoff
forces log₂N beyond it whenever the original endpoint holds. The exact
sqrt(min(N,d)) denominator remains present. No fixed-power replacement for
the lower endpoint, dimension exclusion, or numerical final cutoff is imposed.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.HDP.Metric.FullRangeCutoff

/-- A genuine endpoint with numerator at least one and distortion below
1/sqrt(T) forces the point count past T. -/
theorem threshold_lt_of_endpoint {L R N T η : ℝ}
    (hL : 1 ≤ L) (hR : 0 < R) (hRN : R ≤ N) (hT : 0 < T)
    (hη : L ^ (5001 / 10000 : ℝ) / Real.sqrt R < η)
    (hsmall : η < 1 / Real.sqrt T) : T < N := by
  have hpow : 1 ≤ L ^ (5001 / 10000 : ℝ) :=
    Real.one_le_rpow hL (by norm_num)
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hηpos : 0 < η := lt_trans
    (div_pos (lt_of_lt_of_le zero_lt_one hpow) hsR) hη
  have hbig : 1 < η * Real.sqrt R := hpow.trans_lt ((div_lt_iff₀ hsR).mp hη)
  have hsmallmul : η * Real.sqrt T < 1 :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr hT)).mp hsmall
  by_contra hNT
  have hNT' : N ≤ T := le_of_not_gt hNT
  have hs : Real.sqrt R ≤ Real.sqrt T := Real.sqrt_le_sqrt (hRN.trans hNT')
  have hcompare := mul_le_mul_of_nonneg_left hs hηpos.le
  linarith only [hbig, hsmallmul, hcompare]

/-- The actual full endpoint permits a sufficiently small absolute cutoff
to force log₂N beyond any prescribed fixed real threshold. All N,d≥2
remain in the quantified domain and the cutoff is chosen before them. -/
theorem exists_cutoff_for_log_threshold (A : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 / 2 ∧
      ∀ (N d : ℕ) (η : ℝ), 2 ≤ N → 2 ≤ d →
        (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
          Real.sqrt (min (N : ℝ) (d : ℝ)) < η →
        η < η₀ → A < Real.logb 2 (N : ℝ) := by
  let T : ℝ := (2 : ℝ) ^ A
  have hT : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  let η₀ : ℝ := min (1 / 4) (1 / Real.sqrt T)
  have hcut : 0 < η₀ := lt_min (by norm_num) (div_pos zero_lt_one (Real.sqrt_pos.mpr hT))
  refine ⟨η₀, hcut, ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · intro N d η hN hd hη hsmall
    have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hdreal : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hlog : 1 ≤ Real.logb 2 (N : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2) hNreal
      simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
    have hlarge : T < (N : ℝ) := threshold_lt_of_endpoint hlog
      (lt_min (by linarith only [hNreal]) hdreal) (min_le_left _ _) hT hη
      (hsmall.trans_le (min_le_right _ _))
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hT hlarge
    simpa only [T, Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)] using h

end NumStability.HDP.Metric.FullRangeCutoff
