import ComputationalMathematics.HDP.Metric.RoundedJLPreembeddingAssembly
import ComputationalMathematics.HDP.Metric.PreembeddingDimensionCutoff
import ComputationalMathematics.HDP.Metric.RoundedParameterExistence
import ComputationalMathematics.HDP.Metric.RoundedCountingGap

/-!
# Full-range nonlinear finite-set JL dimension lower bounds

The actual rounded encoder, its cardinality estimate and the actual finite-JL
pre-embedding construct one set of exactly N distinct points before every
target dimension and arbitrary finite-domain map. The original fractional
endpoint, including min(N,d), discharges every numerical premise. A single
positive universal constant and cutoff also give the ordinary-distance
corollary with exactly eta=2epsilon+epsilon^2 in its range and bound.

This is a reusable mathematical result. It is not a source alias, audit
judgment or source-claim acceptance record.
-/

noncomputable section
set_option autoImplicit false

namespace NumStability.HDP.Metric.RoundedJohnsonLindenstraussLowerBound

open RoundedJLPreembeddingAssembly PreembeddingDimensionCutoff
  RoundedParameterExistence RoundedCountingGap CommonTargetDimension FloorSignalDecode

/-- Universal lower-bound constants on the complete fractional-power
small-distortion range, for squared distances and arbitrary finite-set maps. -/
theorem exists_full_range_squared_lower_bound :
    ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ η₀ < 1 / 2 ∧
      ∀ (N d : ℕ) (η : ℝ), 2 ≤ N → 2 ≤ d →
        (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
          Real.sqrt (min (N : ℝ) (d : ℝ)) < η → η < η₀ →
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = N ∧
          ∀ m : ℕ, ∀ f : T → EuclideanSpace ℝ (Fin m),
            (∀ p q : T,
              (1 - η) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
                ‖f p - f q‖ ^ 2 ∧
              ‖f p - f q‖ ^ 2 ≤ (1 + η) *
                ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2) →
            c * (1 / η ^ 2) * Real.logb 2 (η ^ 2 * (N : ℝ)) ≤ (m : ℝ) := by
  obtain ⟨K, hK, hgeometry⟩ := exists_exactN_hardset_of_preembedding_count_gap
  obtain ⟨η₀, hcutpos, hcut96, hdimension⟩ := exists_cutoff_for_preembedding_dimension K hK
  let c : ℝ := 1 / (9 * 8192 * 5001)
  have hc : 0 < c := by norm_num [c]
  refine ⟨c, η₀, hc, hcutpos, hcut96.trans (by norm_num), ?_⟩
  intro N d η hN hd hlower hsmall
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith only [hNreal]
  have hdpos : 0 < d := by omega
  have hLone : 1 ≤ Real.logb 2 (N : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hNreal
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hRpos : 0 < min (N : ℝ) (d : ℝ) := by
    apply lt_min hNpos
    exact_mod_cast hdpos
  have hη : 0 < η := lt_trans (div_pos
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hLone) _)
    (Real.sqrt_pos.mpr hRpos)) hlower
  have hη96 : η ≤ 1 / 96 := (hsmall.trans hcut96).le
  have hβ : 0 < 3 * η := by positivity
  have hβ32 : 3 * η ≤ 1 / 32 := by linarith only [hη96]
  have hβlower : (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
      Real.sqrt (min (N : ℝ) (d : ℝ)) < 3 * η := by
    linarith only [hlower, hη]
  obtain ⟨Δ, Q, hΔ, hsize, h2k, hratio⟩ :=
    exists_rounded_parameters hN hd hβ hβ32 hβlower
  have hprod : 1 < η ^ 2 * (N : ℝ) := hLone.trans_lt
    (RoundedParameterLogarithms.endpoint_implies_point_log_lt_eta_sq_count hN hd hη hlower)
  have ht : 0 < Real.logb 2 (η ^ 2 * (N : ℝ)) := Real.logb_pos (by norm_num) hprod
  let B : ℝ := c * (1 / η ^ 2) * Real.logb 2 (η ^ 2 * (N : ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  have hlogcompare : Real.logb 2 (η ^ 2 * (N : ℝ)) ≤
      Real.logb 2 ((3 * η) ^ 2 * (N : ℝ)) := by
    apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (sq_pos_of_pos hη) hNpos)
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg η]) hNpos.le
  have hBidentity : B = (1 / (3 * η) ^ 2) *
      Real.logb 2 (η ^ 2 * (N : ℝ)) / (8192 * 5001) := by
    dsimp [B, c]
    simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]
    ring
  have hBratio : B ≤
      (Q : ℝ) * (sparseSize (3 * η) : ℝ) *
        Real.logb 2 ((Δ : ℝ) / (2 * (sparseSize (3 * η) : ℝ))) /
        ((Δ : ℝ) * Real.logb 2 (1 + 4 / (3 * η)) + (Q : ℝ) * Real.logb 2 65) := by
    calc
      B = (1 / (3 * η) ^ 2) * Real.logb 2 (η ^ 2 * (N : ℝ)) / (8192 * 5001) := hBidentity
      _ ≤ (1 / (3 * η) ^ 2) * Real.logb 2 ((3 * η) ^ 2 * (N : ℝ)) / (8192 * 5001) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogcompare (by positivity)) (by norm_num)
      _ ≤ _ := hratio
  have hk : 0 < sparseSize (3 * η) :=
    Nat.zero_lt_one.trans_le (sparseSize_floor_bounds (3 * η) hβ hβ32).1
  have hcount := code_bound_lt_binomial_power_of_dimension_lt
    Δ (sparseSize (3 * η)) Q (maxSubthresholdDimension B) (3 * η) hβ hk h2k
      ((maxSubthresholdDimension_spec B hB).1.trans_le hBratio)
  apply hgeometry N d Δ Q hN hdpos hΔ hsize η hη hη96 B hB
    (hdimension N d η hN hd hlower hsmall)
  simpa only [Nat.cast_pow] using hcount

/-- The same universal constants simultaneously give the squared-distance
theorem and its ordinary-distance corollary. The exact transform
2epsilon+epsilon^2 occurs in both the corollary's admissible range and bound. -/
theorem exists_full_range_squared_and_ordinary_lower_bounds :
    ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ η₀ < 1 / 2 ∧
      (∀ (N d : ℕ) (η : ℝ), 2 ≤ N → 2 ≤ d →
        (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
          Real.sqrt (min (N : ℝ) (d : ℝ)) < η → η < η₀ →
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = N ∧
          ∀ m : ℕ, ∀ f : T → EuclideanSpace ℝ (Fin m),
            (∀ p q : T,
              (1 - η) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
                ‖f p - f q‖ ^ 2 ∧
              ‖f p - f q‖ ^ 2 ≤ (1 + η) *
                ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2) →
            c * (1 / η ^ 2) * Real.logb 2 (η ^ 2 * (N : ℝ)) ≤ (m : ℝ)) ∧
      (∀ (N d : ℕ) (ε : ℝ), 2 ≤ N → 2 ≤ d → 0 < ε →
        (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
          Real.sqrt (min (N : ℝ) (d : ℝ)) < 2 * ε + ε ^ 2 →
        2 * ε + ε ^ 2 < η₀ →
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = N ∧
          ∀ m : ℕ, ∀ f : T → EuclideanSpace ℝ (Fin m),
            (∀ p q : T,
              (1 - ε) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ≤
                ‖f p - f q‖ ∧
              ‖f p - f q‖ ≤ (1 + ε) *
                ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖) →
            c * (1 / (2 * ε + ε ^ 2) ^ 2) *
              Real.logb 2 ((2 * ε + ε ^ 2) ^ 2 * (N : ℝ)) ≤ (m : ℝ)) := by
  obtain ⟨c, η₀, hc, hcutpos, hcut, hsquared⟩ := exists_full_range_squared_lower_bound
  refine ⟨c, η₀, hc, hcutpos, hcut, hsquared, ?_⟩
  intro N d ε hN hd hε hlower hsmall
  obtain ⟨T, hTcard, hT⟩ := hsquared N d (2 * ε + ε ^ 2) hN hd hlower hsmall
  refine ⟨T, hTcard, ?_⟩
  intro m f hf
  apply hT m f
  have hordinary : ∀ p q : T,
      (1 - ε) * dist (p : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)) ≤
        dist (f p) (f q) ∧
      dist (f p) (f q) ≤ (1 + ε) *
        dist (p : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)) := by
    simpa only [dist_eq_norm] using hf
  have hs := DistanceDistortionComposition.squared_distance_bounds
    (fun p : T => p.val) f hε.le hordinary
  simpa only [dist_eq_norm] using hs

end NumStability.HDP.Metric.RoundedJohnsonLindenstraussLowerBound
