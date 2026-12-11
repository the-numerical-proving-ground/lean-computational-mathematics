import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Quantitative ratio estimates for the actual rounded parameter bounds

These scalar estimates combine the explicit anchor, support and data-budget
bounds and the proved logarithmic margin. Integer parameter construction and
specialization to the original endpoint are separate uses of these estimates.
No embedding, code, counting or optimality profile is an input.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.HDP.Metric.RoundedParameterRatio

/-- The actual quantitative budget bounds leave the entire required
point-count/support ratio, including the small fractional logarithmic margin. -/
theorem coordinate_ratio_lower_bound {N A L ρ Δ k : ℝ}
    (hN : 0 < N) (hA : 0 < A) (hρ : 0 < ρ)
    (hAL : A ≤ L) (hΔ : N / (8 * A) ≤ Δ)
    (hklo : ρ / 512 ≤ k) (hkhi : k ≤ ρ / 256) :
    N / (L * ρ) ≤ Δ / (2 * k) := by
  have hk : 0 < k := (div_pos hρ (by norm_num)).trans_le hklo
  have hΔpos : 0 < Δ := (div_pos hN (mul_pos (by norm_num) hA)).trans_le hΔ
  calc
    N / (L * ρ) ≤ N / (A * ρ) := div_le_div_of_nonneg_left hN.le
      (mul_pos hA hρ) (mul_le_mul_of_nonneg_right hAL hρ.le)
    _ ≤ 16 * N / (A * ρ) := div_le_div_of_nonneg_right (by linarith only [hN])
      (mul_nonneg hA.le hρ.le)
    _ = (N / (8 * A)) / (2 * (ρ / 256)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ ≤ Δ / (2 * k) := div_le_div₀ hΔpos.le hΔ (mul_pos (by norm_num) hk)
      (mul_le_mul_of_nonneg_left hkhi (by norm_num))

/-- The explicit small logarithmic margin and actual integer-rounding
bounds yield a universal ratio constant, with no logarithmic factor lost. -/
theorem dimension_ratio_lower_bound {N A L ρ Δ Q k t : ℝ}
    (hN : 0 < N) (hA : 0 < A) (hL : 0 < L) (hρ : 0 < ρ) (ht : 0 < t)
    (hAL : A ≤ L) (hΔlo : N / (8 * A) ≤ Δ) (hΔhi : Δ ≤ N / (4 * A))
    (hQlo : N / 4 ≤ Q) (hQhi : Q ≤ N / 2)
    (hklo : ρ / 512 ≤ k) (hkhi : k ≤ ρ / 256)
    (hmargin : t / 5001 < Real.logb 2 (N / ρ) - Real.logb 2 L) :
    ρ * t / (8192 * 5001) ≤
      Q * k * Real.logb 2 (Δ / (2 * k)) / (Δ * A + Q * Real.logb 2 65) := by
  have hQ : 0 < Q := (div_pos hN (by norm_num)).trans_le hQlo
  have hk : 0 < k := (div_pos hρ (by norm_num)).trans_le hklo
  have hΔ : 0 < Δ := (div_pos hN (mul_pos (by norm_num) hA)).trans_le hΔlo
  have hratio := coordinate_ratio_lower_bound hN hA hρ hAL hΔlo hklo hkhi
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hN (mul_pos hL hρ)) hratio
  have hid : N / (L * ρ) = (N / ρ) / L := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hid, Real.logb_div (div_ne_zero hN.ne' hρ.ne') hL.ne'] at hlog
  have hlogratio : t / 5001 < Real.logb 2 (Δ / (2 * k)) := hmargin.trans_le hlog
  have h65pos : 0 < Real.logb 2 (65 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have h65 : Real.logb 2 (65 : ℝ) ≤ 7 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 65) (by norm_num : (65 : ℝ) ≤ (2 : ℝ) ^ 7)
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_ofNat, mul_one] using h
  have hΔA : Δ * A ≤ N / 4 := by
    have h := mul_le_mul_of_nonneg_right hΔhi hA.le
    rwa [div_mul_eq_div_div, div_mul_cancel₀ _ hA.ne'] at h
  have hQ65 : Q * Real.logb 2 65 ≤ (N / 2) * 7 :=
    mul_le_mul hQhi h65 h65pos.le (by positivity)
  have hDupper : Δ * A + Q * Real.logb 2 65 ≤ 4 * N := by
    linarith only [hΔA, hQ65, hN]
  have hDpos : 0 < Δ * A + Q * Real.logb 2 65 :=
    add_pos (mul_pos hΔ hA) (mul_pos hQ h65pos)
  have hnum : N * ρ * t / (2048 * 5001) ≤ Q * k * Real.logb 2 (Δ / (2 * k)) := by
    calc
      N * ρ * t / (2048 * 5001) = (N / 4) * (ρ / 512) * (t / 5001) := by ring
      _ ≤ Q * k * Real.logb 2 (Δ / (2 * k)) :=
        mul_le_mul (mul_le_mul hQlo hklo (by positivity) hQ.le)
          hlogratio.le (by positivity) (mul_nonneg hQ.le hk.le)
  apply (le_div_iff₀ hDpos).mpr
  calc
    (ρ * t / (8192 * 5001)) * (Δ * A + Q * Real.logb 2 65) ≤
        (ρ * t / (8192 * 5001)) * (4 * N) :=
      mul_le_mul_of_nonneg_left hDupper (by positivity)
    _ = N * ρ * t / (2048 * 5001) := by ring
    _ ≤ Q * k * Real.logb 2 (Δ / (2 * k)) := hnum

end NumStability.HDP.Metric.RoundedParameterRatio
