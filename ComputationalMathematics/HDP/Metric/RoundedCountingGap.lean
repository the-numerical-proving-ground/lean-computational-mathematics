import ComputationalMathematics.HDP.Combinatorics.BinomialEntropyLowerBound

/-!
# Explicit logarithmic thresholds imply the actual rounded-code count gap

The actual binomial family bound and the actual positive code alphabet bases
give a concrete dimension threshold. The conclusion is a strict inequality
between genuine cardinality bounds, not a supplied counting or encoding profile.
The eventual choice of support, anchor and family parameters remains separate.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.HDP.Metric.RoundedCountingGap

open NumStability.HDP.Combinatorics.BinomialEntropyLowerBound

/-- An explicit strict logarithmic inequality gives the actual cardinal gap
between the constructed code bound and the ordered support family. -/
theorem code_bound_lt_binomial_power_of_log_gap (Δ k Q m : ℕ) (η : ℝ)
    (hη : 0 < η) (hk : 0 < k) (hkΔ : 2 * k ≤ Δ)
    (hgap : (m : ℝ) * ((Δ : ℝ) * Real.logb 2 (1 + 4 / η) +
      (Q : ℝ) * Real.logb 2 65) <
      (Q : ℝ) * (k : ℝ) * Real.logb 2 ((Δ : ℝ) / (2 * (k : ℝ)))) :
    (1 + 4 / η) ^ (m * Δ) * (65 : ℝ) ^ (m * Q) < (Δ.choose k : ℝ) ^ Q := by
  have hA : 0 < 1 + 4 / η := by positivity
  have hc : (0 : ℝ) < (Δ.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ Δ by omega)
  apply (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    (mul_pos (pow_pos hA _) (pow_pos (by norm_num) _)) (pow_pos hc _)).mp
  calc
    Real.logb 2 ((1 + 4 / η) ^ (m * Δ) * (65 : ℝ) ^ (m * Q)) =
        (m : ℝ) * ((Δ : ℝ) * Real.logb 2 (1 + 4 / η) + (Q : ℝ) * Real.logb 2 65) := by
      rw [Real.logb_mul (pow_ne_zero _ hA.ne') (pow_ne_zero _ (by norm_num : (65 : ℝ) ≠ 0))]
      simp only [Real.logb_pow, Nat.cast_mul]
      ring
    _ < (Q : ℝ) * (k : ℝ) * Real.logb 2 ((Δ : ℝ) / (2 * (k : ℝ))) := hgap
    _ ≤ Real.logb 2 ((Δ.choose k : ℝ) ^ Q) := ordered_family_logb_lower_bound Q hk hkΔ

/-- The denominator is genuinely positive on the natural support range, so
an explicit dimension-ratio threshold suffices for the actual count gap. -/
theorem code_bound_lt_binomial_power_of_dimension_lt (Δ k Q m : ℕ) (η : ℝ)
    (hη : 0 < η) (hk : 0 < k) (hkΔ : 2 * k ≤ Δ)
    (hm : (m : ℝ) <
      ((Q : ℝ) * (k : ℝ) * Real.logb 2 ((Δ : ℝ) / (2 * (k : ℝ)))) /
      ((Δ : ℝ) * Real.logb 2 (1 + 4 / η) + (Q : ℝ) * Real.logb 2 65)) :
    (1 + 4 / η) ^ (m * Δ) * (65 : ℝ) ^ (m * Q) < (Δ.choose k : ℝ) ^ Q := by
  have hΔ : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hA : 1 < 1 + 4 / η := by have h := div_pos (by norm_num : (0 : ℝ) < 4) hη; linarith
  have hlogA : 0 < Real.logb 2 (1 + 4 / η) := Real.logb_pos (by norm_num) hA
  have hlog65 : 0 < Real.logb 2 (65 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hD : 0 < (Δ : ℝ) * Real.logb 2 (1 + 4 / η) + (Q : ℝ) * Real.logb 2 65 :=
    add_pos_of_pos_of_nonneg (mul_pos hΔ hlogA) (mul_nonneg (Nat.cast_nonneg _) hlog65.le)
  exact code_bound_lt_binomial_power_of_log_gap Δ k Q m η hη hk hkΔ ((lt_div_iff₀ hD).mp hm)

end NumStability.HDP.Metric.RoundedCountingGap
