import ComputationalMathematics.HDP.Matrix.CovarianceEstimation
import ComputationalMathematics.HDP.Matrix.CovarianceSampleComplexity
import Mathlib.Tactic

/-!
# Covariance bounds with a totalized trace ratio

Keeping the population trace gives an intrinsic expectation rate and an
explicit sample threshold. Here the real trace/norm quotient is deliberately
zero when the population matrix is zero. Monotonicity compares the intrinsic
rate with the ambient dimension bound; source conventions are separate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Matrix.CovarianceIntrinsicDimension
open NumStability
open RankOneSamples CenteredRankOneVariance

lemma trace_scale_rate_le_192_intrinsic {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {K t r d : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r) (hd : 0 ≤ d) (hrt : r ≤ t)
    (htr : t ≤ d * r) :
    (24 / (m : ℝ)) *
        (Real.sqrt ((m : ℝ) * (K ^ 2 * t) * r) * Real.sqrt (1 + Real.log (n : ℝ)) +
          (K ^ 2 * t + r) * (1 + Real.log (n : ℝ))) ≤
      192 * (Real.sqrt (K ^ 2 * d * Real.log (n : ℝ) / (m : ℝ)) +
        K ^ 2 * d * Real.log (n : ℝ) / (m : ℝ)) * r := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 ≤ (m : ℝ) := hmpos.le
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht0 : 0 ≤ t := hr.trans hrt
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2 := Real.log_two_gt_d9
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2
    linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hU0 : 0 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hU : 1 + Real.log (n : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith
  have hM0 : 0 ≤ K ^ 2 * t := mul_nonneg (sq_nonneg K) ht0
  have hM : K ^ 2 * t ≤ K ^ 2 * d * r := by
    nlinarith [mul_le_mul_of_nonneg_left htr (sq_nonneg K)]
  have hrtM : r ≤ K ^ 2 * t := by
    have h := mul_le_mul_of_nonneg_right hK2 ht0
    nlinarith
  have hR : K ^ 2 * t + r ≤ 2 * (K ^ 2 * d * r) := by linarith
  let B : ℝ := K ^ 2 * d * Real.log (n : ℝ) / (m : ℝ)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hrootLog : Real.sqrt (1 + Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hlog0]
  have hrootM : Real.sqrt ((m : ℝ) * (K ^ 2 * t) * r) ≤
      Real.sqrt ((m : ℝ) * (K ^ 2 * d * r) * r) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hm0) hr
  have hrootR : Real.sqrt ((m : ℝ) * (K ^ 2 * d * r) * r) =
      Real.sqrt ((m : ℝ) * K ^ 2 * d) * r := by
    rw [show (m : ℝ) * (K ^ 2 * d * r) * r =
      ((m : ℝ) * K ^ 2 * d) * r ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg hr]
  have hrootN : Real.sqrt ((m : ℝ) * K ^ 2 * d * Real.log (n : ℝ)) =
      (m : ℝ) * Real.sqrt B := by
    have he : (m : ℝ) * K ^ 2 * d * Real.log (n : ℝ) = (m : ℝ) ^ 2 * B := by
      dsimp [B]
      field_simp [hmne]
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hm0]
  have hfirst : Real.sqrt ((m : ℝ) * (K ^ 2 * t) * r) *
      Real.sqrt (1 + Real.log (n : ℝ)) ≤ 2 * (m : ℝ) * Real.sqrt B * r := by
    calc
      _ ≤ Real.sqrt ((m : ℝ) * (K ^ 2 * d * r) * r) *
          (2 * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul hrootM hrootLog (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * r * Real.sqrt ((m : ℝ) * K ^ 2 * d * Real.log (n : ℝ)) := by
        rw [hrootR, Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) * K ^ 2 * d)]
        ring
      _ = _ := by rw [hrootN]; ring
  have hsecond : (K ^ 2 * t + r) * (1 + Real.log (n : ℝ)) ≤
      8 * (m : ℝ) * B * r := by
    calc
      _ ≤ (2 * (K ^ 2 * d * r)) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul hR hU hU0 (by positivity)
      _ = _ := by dsimp [B]; field_simp [hmne]; ring
  calc
    _ ≤ (24 / (m : ℝ)) *
        (2 * (m : ℝ) * Real.sqrt B * r + 8 * (m : ℝ) * B * r) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = 48 * Real.sqrt B * r + 192 * B * r := by field_simp [hmne]; ring
    _ ≤ 192 * (Real.sqrt B + B) * r := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg B) hr]


/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} : MeasurableSpace (Mat n) := borel _
local instance realMatrixBorelSpace {n : ℕ} : BorelSpace (Mat n) := ⟨rfl⟩

/-- Totalized intrinsic rate, with the zero-mean-matrix endpoint explicit in the quotient. -/
@[nolint unusedArguments]
theorem expected_iid_secondMoment_error_le_intrinsic_192 {n m : ℕ}
    (hn : 2 ≤ n) (hm : 0 < m)
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs) [IsProbabilityMeasure Q]
    (X : Ω → Vec n) (hX : Measurable X) (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P))
    (Xi : Fin m → Ωs → Vec n) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi Q) (hid : ∀ i, IdentDistrib (Xi i) X Q P) :
    let S : Mat n := meanOuter P X
    let d : ℝ := Matrix.trace S / realMatrixOperatorNorm S
    let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
      ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - S)
    0 ≤ d ∧ d ≤ (n : ℝ) ∧
    Integrable error Q ∧ (∫ ω, error ω ∂Q) ≤
      192 * (Real.sqrt (K ^ 2 * d * Real.log (n : ℝ) / (m : ℝ)) +
        K ^ 2 * d * Real.log (n : ℝ) / (m : ℝ)) * realMatrixOperatorNorm S := by
  let S : Mat n := meanOuter P X
  let d : ℝ := Matrix.trace S / realMatrixOperatorNorm S
  obtain ⟨_, _, _, hl, hu⟩ := CovarianceEstimation.population_moment_data P X hX h2
  have hR0 : 0 ≤ realMatrixOperatorNorm S := norm_nonneg (realMatrixContinuousLinearMap S)
  have hT0 : 0 ≤ Matrix.trace S := hR0.trans hl
  have hd0 : 0 ≤ d := div_nonneg hT0 hR0
  have hTzero (hR : realMatrixOperatorNorm S = 0) : Matrix.trace S = 0 := by
    have hh := hu
    change Matrix.trace S ≤ (n : ℝ) * realMatrixOperatorNorm S at hh
    rw [hR, mul_zero] at hh
    exact le_antisymm hh hT0
  have hdUpper : d ≤ (n : ℝ) := by
    by_cases hR : realMatrixOperatorNorm S = 0
    · simp only [d, hR, div_zero]
      exact Nat.cast_nonneg _
    · exact (div_le_iff₀ (lt_of_le_of_ne hR0 (Ne.symm hR))).2 hu
  have hTd : Matrix.trace S ≤ d * realMatrixOperatorNorm S := by
    by_cases hR : realMatrixOperatorNorm S = 0
    · simp only [hTzero hR, hR, mul_zero, le_refl]
    · dsimp only [d]
      rw [div_mul_cancel₀ _ hR]
  let M : ℝ := K ^ 2 * Matrix.trace S
  have hM0 : 0 ≤ M := mul_nonneg (sq_nonneg K) hT0
  obtain ⟨_, hmean, hbound⟩ :=
    CovarianceEstimation.iid_outer_mean_and_bound P Q X Xi hX h2 hid K hK hb
  have hn0 : 0 < n := by omega
  have he := BoundedSampleSecondMoment.expected_sample_second_moment_error_le
    hn0 hm Q Xi hXi hind S hmean hM0 hbound
  have hr := trace_scale_rate_le_192_intrinsic hn hm hK hR0 hd0 hl hTd
  exact ⟨hd0, hdUpper, he.1, he.2.trans hr⟩


/-- The scalar covariance rate increases with its nonnegative dimension factor. -/
lemma covariance_rate_mono_dimension {K d e L m R : ℝ}
    (hde : d ≤ e) (hL : 0 ≤ L) (hm : 0 ≤ m) (hR : 0 ≤ R) :
    192 * (Real.sqrt (K ^ 2 * d * L / m) + K ^ 2 * d * L / m) * R ≤
      192 * (Real.sqrt (K ^ 2 * e * L / m) + K ^ 2 * e * L / m) * R := by
  have hnum : K ^ 2 * d * L / m ≤ K ^ 2 * e * L / m :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hde (sq_nonneg K)) hL) hm
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hnum) hnum) (by norm_num)) hR

/-- An explicit intrinsic sample threshold, with the population factor K² visible.
This is a mathematical consequence under the totalized quotient convention only. -/
theorem expected_iid_secondMoment_error_le_intrinsic_epsilon {n m : ℕ}
    (hn : 2 ≤ n) (hm : 0 < m)
    {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ωs) [IsProbabilityMeasure Q]
    (X : Ω → Vec n) (hX : Measurable X) (h2 : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ᵐ ω ∂P, ‖X ω‖ ≤ K * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P))
    (Xi : Fin m → Ωs → Vec n) (hXi : ∀ i, Measurable (Xi i))
    (hind : iIndepFun Xi Q) (hid : ∀ i, IdentDistrib (Xi i) X Q P)
    (epsilon : ℝ) (he : 0 < epsilon) (he1 : epsilon < 1)
    (hsample : 147456 * K ^ 2 *
      (Matrix.trace (meanOuter P X) / realMatrixOperatorNorm (meanOuter P X)) *
      Real.log (n : ℝ) / epsilon ^ 2 ≤ (m : ℝ)) :
    let S : Mat n := meanOuter P X
    let error : Ωs → ℝ := fun ω => realMatrixOperatorNorm
      ((m : ℝ)⁻¹ • (∑ i : Fin m, outer (Xi i ω)) - S)
    Integrable error Q ∧ (∫ ω, error ω ∂Q) ≤ epsilon * realMatrixOperatorNorm S := by
  obtain ⟨_, _, hi, hbound⟩ := expected_iid_secondMoment_error_le_intrinsic_192
    hn hm P Q X hX h2 K hK hb Xi hXi hind hid
  have hstep := CovarianceSampleComplexity.rate_le_epsilon he he1.le (Nat.cast_pos.mpr hm)
    (show 147456 * (K ^ 2 *
      (Matrix.trace (meanOuter P X) / realMatrixOperatorNorm (meanOuter P X)) *
      Real.log (n : ℝ)) / epsilon ^ 2 ≤ (m : ℝ) by
      simpa only [mul_assoc] using hsample)
  refine ⟨hi, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hstep (norm_nonneg (realMatrixContinuousLinearMap _))

end NumStability.HDP.Matrix.CovarianceIntrinsicDimension
