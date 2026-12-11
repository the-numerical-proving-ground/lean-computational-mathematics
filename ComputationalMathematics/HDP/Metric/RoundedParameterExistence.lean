import ComputationalMathematics.HDP.Metric.RoundedParameterLogarithms
import ComputationalMathematics.HDP.Metric.RoundedParameterRatio
import ComputationalMathematics.HDP.Metric.RoundedBudgetFloors
import ComputationalMathematics.HDP.Metric.FloorSignalDecode

/-!
# Existence of rounded parameters on the full fractional-power JL range

Natural-number floors construct the anchor and data counts. Their total point budget,
admissible support size and explicit dimension-ratio estimate follow from the lower
bound on the distortion alone. No scalar allocation or count-gap profile is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace NumStability.HDP.Metric.RoundedParameterExistence

open FloorSignalDecode RoundedBudgetFloors RoundedParameterLogarithms RoundedParameterRatio

/-- Integer parameters exist on the whole fractional-power range
`(log₂ N)^(5001/10000) / √(min N d) < η ≤ 1/32` and retain the full `log₂(η²N)`
factor with an explicit universal constant. -/
theorem exists_rounded_parameters {N d : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hd : 2 ≤ d) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (hlower : (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
      Real.sqrt (min (N : ℝ) (d : ℝ)) < η) :
    ∃ Δ Q : ℕ, 0 < Δ ∧ 1 + Δ + Q ≤ N ∧ 2 * sparseSize η ≤ Δ ∧
      (1 / η ^ 2) * Real.logb 2 (η ^ 2 * (N : ℝ)) / (8192 * 5001) ≤
        (Q : ℝ) * (sparseSize η : ℝ) *
          Real.logb 2 ((Δ : ℝ) / (2 * (sparseSize η : ℝ))) /
          ((Δ : ℝ) * Real.logb 2 (1 + 4 / η) + (Q : ℝ) * Real.logb 2 65) := by
  let L : ℝ := Real.logb 2 (N : ℝ)
  let A : ℝ := Real.logb 2 (1 + 4 / η)
  let ρ : ℝ := 1 / η ^ 2
  let t : ℝ := Real.logb 2 (η ^ 2 * (N : ℝ))
  let Δ : ℕ := delta N A
  let Q : ℕ := q N
  let k : ℕ := sparseSize η
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith only [hNreal]
  have hLone : 1 ≤ L := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hNreal
    simpa only [L, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hLpos := lt_of_lt_of_le zero_lt_one hLone
  have hLprod : L < η ^ 2 * (N : ℝ) :=
    endpoint_implies_point_log_lt_eta_sq_count hN hd hη hlower
  have hprod : 1 < η ^ 2 * (N : ℝ) := hLone.trans_lt hLprod
  obtain ⟨hNbig, hAone, hAL, hroom⟩ := anchor_log_bounds hNpos hη hη32 hprod
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hAone
  have hNfour : 4 ≤ N := by
    have h : (4 : ℝ) ≤ N := by linarith only [hNbig]
    exact_mod_cast h
  obtain ⟨hΔone, hΔlo, hΔhi⟩ := delta_bounds N A hAone hroom
  obtain ⟨hQone, hQlo, hQhi⟩ := q_bounds N hNfour
  obtain ⟨hkone, hklo', hkhi'⟩ := sparseSize_floor_bounds η hη hη32
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have ht : 0 < t := Real.logb_pos (by norm_num) hprod
  have hρ512 : ρ / 512 = 1 / (512 * η ^ 2) := by
    dsimp [ρ]
    rw [div_div, mul_comm (η ^ 2) (512 : ℝ)]
  have hρ256 : ρ / 256 = 1 / (256 * η ^ 2) := by
    dsimp [ρ]
    rw [div_div, mul_comm (η ^ 2) (256 : ℝ)]
  have hklo : ρ / 512 ≤ (k : ℝ) := by rw [hρ512]; exact hklo'
  have hkhi : (k : ℝ) ≤ ρ / 256 := by rw [hρ256]; exact hkhi'
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_one.trans_le hkone)
  have hLrho : L * ρ < (N : ℝ) := by
    have h : L / η ^ 2 < (N : ℝ) := (div_lt_iff₀ (sq_pos_of_pos hη)).mpr
      (by simpa only [mul_comm] using hLprod)
    simpa only [ρ, div_eq_mul_inv, one_mul] using h
  have hratioone : 1 < (N : ℝ) / (L * ρ) :=
    (lt_div_iff₀ (mul_pos hLpos hρ)).mpr (by simpa only [one_mul] using hLrho)
  have hcoord := coordinate_ratio_lower_bound hNpos hApos hρ hAL hΔlo hklo hkhi
  have h2kreal : 2 * (k : ℝ) < (Δ : ℝ) := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hkpos)).mp
      (hratioone.trans_le hcoord)
    simpa only [one_mul] using h
  have h2k : 2 * k ≤ Δ := by exact_mod_cast h2kreal.le
  have hNrho : (N : ℝ) / ρ = η ^ 2 * (N : ℝ) := by
    dsimp [ρ]
    rw [div_div_eq_mul_div, div_one]
    ring
  have hmargin : t / 5001 < Real.logb 2 ((N : ℝ) / ρ) - Real.logb 2 L := by
    rw [hNrho]
    exact FullRangeLogarithm.full_range_logarithmic_margin hN hd hlower
  have hratio := dimension_ratio_lower_bound hNpos hApos hLpos hρ ht hAL hΔlo hΔhi
    hQlo hQhi hklo hkhi hmargin
  exact ⟨Δ, Q, Nat.zero_lt_one.trans_le hΔone, total_budget_le N A hAone hNfour, h2k, hratio⟩

end NumStability.HDP.Metric.RoundedParameterExistence
