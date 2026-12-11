import ComputationalMathematics.HDP.Metric.FullRangeCutoff

/-!
# The full fractional endpoint supplies the genuine pre-embedding dimension

For every fixed positive finite-JL upper constant K, a positive absolute
distortion cutoff below 1/96 is chosen before all N,d. The original endpoint
with sqrt(min(N,d)) then implies the exact upper-embedding dimension needed
at ordinary error eta/4. Natural and base-two logarithms retain their actual
factor log 2. No embedding, dimension or asymptotic profile is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace NumStability.HDP.Metric.PreembeddingDimensionCutoff

private theorem dimension_of_power_endpoint {K L R D η : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRD : R ≤ D)
    (hendpoint : L ^ (5001 / 10000 : ℝ) / Real.sqrt R < η)
    (hgrowth : 16 * K * Real.log 2 ≤ L ^ (1 / 5000 : ℝ)) :
    (K / (η / 4) ^ 2) * (L * Real.log 2) ≤ D := by
  have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hp : 0 < L ^ (5001 / 10000 : ℝ) := Real.rpow_pos_of_pos hL _
  have hη : 0 < η := (div_pos hp hsqrt).trans hendpoint
  have hmul : L ^ (5001 / 10000 : ℝ) < η * Real.sqrt R :=
    (div_lt_iff₀ hsqrt).mp hendpoint
  have hsq : (L ^ (5001 / 10000 : ℝ)) ^ 2 < η ^ 2 * R := by
    have h := (sq_lt_sq₀ hp.le (mul_nonneg hη.le hsqrt.le)).mpr hmul
    simpa only [mul_pow, Real.sq_sqrt hR.le] using h
  have hpower : L ^ (5001 / 5000 : ℝ) =
      (L ^ (5001 / 10000 : ℝ)) ^ 2 := by
    calc
      L ^ (5001 / 5000 : ℝ) = L ^ ((5001 / 10000 : ℝ) * (2 : ℕ)) :=
        congrArg (fun p : ℝ => L ^ p) (by norm_num)
      _ = (L ^ (5001 / 10000 : ℝ)) ^ 2 := Real.rpow_mul_natCast hL.le _ 2
  have hlarge : 16 * K * Real.log 2 * L < η ^ 2 * D := by
    calc
      16 * K * Real.log 2 * L ≤ L ^ (1 / 5000 : ℝ) * L :=
        mul_le_mul_of_nonneg_right hgrowth hL.le
      _ = L ^ ((1 / 5000 : ℝ) + 1) := (Real.rpow_add_one hL.ne' _).symm
      _ = L ^ (5001 / 5000 : ℝ) :=
        congrArg (fun p : ℝ => L ^ p) (by norm_num)
      _ < η ^ 2 * R := by rwa [hpower]
      _ ≤ η ^ 2 * D := mul_le_mul_of_nonneg_left hRD (sq_nonneg η)
  rw [div_mul_eq_mul_div₀]
  apply (div_le_iff₀ (sq_pos_of_pos (show 0 < η / 4 by positivity))).mpr
  nlinarith only [hlarge.le]

/-- A sufficiently small absolute cutoff, chosen before every N,d, turns
the exact original fractional-power endpoint into the genuine finite-JL
dimension hypothesis at ordinary pre-embedding error eta/4. -/
theorem exists_cutoff_for_preembedding_dimension (K : ℝ) (hK : 0 < K) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 / 96 ∧
      ∀ (N d : ℕ) (η : ℝ), 2 ≤ N → 2 ≤ d →
        (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
          Real.sqrt (min (N : ℝ) (d : ℝ)) < η →
        η < η₀ → (K / (η / 4) ^ 2) * Real.log (N : ℝ) ≤ (d : ℝ) := by
  let C : ℝ := 16 * K * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨δ, hδ, _, hcut⟩ :=
    FullRangeCutoff.exists_cutoff_for_log_threshold (C ^ (5000 : ℝ))
  refine ⟨min δ (1 / 192), lt_min hδ (by norm_num), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · intro N d η hN hd hendpoint hsmall
    let L : ℝ := Real.logb 2 (N : ℝ)
    have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hdreal : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hL : 0 < L := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hNreal
    have hthreshold : C ^ (5000 : ℝ) < L :=
      hcut N d η hN hd hendpoint (hsmall.trans_le (min_le_left _ _))
    have hroot : (C ^ (5000 : ℝ)) ^ (1 / 5000 : ℝ) = C := by
      rw [← Real.rpow_mul hC.le,
        show (5000 : ℝ) * (1 / 5000 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hgrowth : C ≤ L ^ (1 / 5000 : ℝ) := by
      rw [← hroot]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hthreshold.le (by norm_num)
    have hlog : L * Real.log 2 = Real.log (N : ℝ) := by
      change (Real.log (N : ℝ) / Real.log 2) * Real.log 2 = Real.log (N : ℝ)
      exact div_mul_cancel₀ _ hlog2.ne'
    have hdimension := dimension_of_power_endpoint hL
      (lt_min (lt_trans zero_lt_one hNreal) hdreal) (min_le_right _ _)
      hendpoint hgrowth
    simpa only [hlog] using hdimension

end NumStability.HDP.Metric.PreembeddingDimensionCutoff
