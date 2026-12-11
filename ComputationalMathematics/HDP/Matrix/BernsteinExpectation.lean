import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein
import ComputationalMathematics.HDP.Probability.BernsteinTailExpectation

/-!
# Expected operator norms of independent bounded real matrix sums

The actual variance matrix and Euclidean operator norm enter a uniform
expectation estimate with constant24 and the exact 1+log(n) factors. Operator
boundedness yields integrability; the zero-variance branch uses a.e. vanishing.
For nonempty families, boundedness itself makes the real bound nonnegative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise ComplexOrder MatrixOrder
namespace NumStability.HDP.Matrix.BernsteinExpectation
open NumStability
open NumStability.MatrixBernsteinGeneralLaw
open NumStability.MatrixBernsteinGeneralLaw.Tail
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
/-- The Borel measurable structure on real square matrices. -/
local instance realMatrixMeasurableSpace {n : ℕ} :
    MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
local instance realMatrixBorelSpace {n : ℕ} :
    BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩

/-- The original independent bounded real matrix data give an integrable sum norm and its expectation bound. -/
theorem expected_real_symmetric_sum_norm_le {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b = X i ω b a)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ) :
    let v : ℝ := realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ)
    Integrable (fun ω => realMatrixOperatorNorm (∑ i, X i ω)) μ ∧
      (∫ ω, realMatrixOperatorNorm (∑ i, X i ω) ∂μ) ≤
        24 * (Real.sqrt v * Real.sqrt (1 + Real.log (n : ℝ)) +
          K * (1 + Real.log (n : ℝ))) := by
  let v : ℝ := realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ)
  let Y : Ω → ℝ := fun ω => realMatrixOperatorNorm (∑ i, X i ω)
  have hiSum : Integrable (fun ω => ∑ i, X i ω) μ := by
    exact integrable_finsetSum Finset.univ
      (fun i _ => (bounded_real_integrable μ (hm i) hK (hb i)).1)
  have hiC := integrable_complexification hiSum
  have hiY : Integrable Y μ := by
    simpa only [norm_complexification_eq_real_operatorNorm, Y] using hiC.norm
  have hv0 : 0 ≤ v := by
    dsimp [v]
    rw [← norm_complexification_eq_real_operatorNorm]
    exact norm_nonneg _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hU : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg hn1]
  refine ⟨hiY, ?_⟩
  change (∫ ω, Y ω ∂μ) ≤ 24 *
    (Real.sqrt v * Real.sqrt (1 + Real.log (n : ℝ)) + K * (1 + Real.log (n : ℝ)))
  by_cases hv : v = 0
  · have hz := real_ae_zero_of_variance_zero μ X hm hsym hK hb hv
    have hall := Filter.eventually_all.2 hz
    have hYzero : Y =ᵐ[μ] 0 := by
      filter_upwards [hall] with ω hω
      have hs : (∑ i, X i ω) = 0 := by
        simp only [Pi.zero_apply] at hω
        simp [hω]
      change realMatrixOperatorNorm (∑ i, X i ω) = 0
      rw [hs, ← norm_complexification_eq_real_operatorNorm]
      simp only [complexification_matrix_zero, norm_zero]
    rw [integral_congr_ae hYzero]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
    have htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y ω} ≤
        (2 * (n : ℝ)) * Real.exp (-(t ^ 2) / (2 * (v + K * t / 3))) := by
      intro t ht
      have hD : 0 < v + K * t / 3 := by positivity
      have h := real_symmetric_norm_tail_bernstein hn μ X hm hsym hmean hK ht hb hind hD
      simpa only [Y, v, div_div, neg_div] using h
    have hD : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have he := NumStability.HDP.Probability.BernsteinTailExpectation.expectation_le_of_bernstein_upper_tail
      hiY hD hvpos hK htail
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog : 1 + Real.log (2 * (n : ℝ)) ≤ 2 * (1 + Real.log (n : ℝ)) := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnpos.ne']
      linarith [Real.log_nonneg hn1]
    have hsqrt : Real.sqrt (1 + Real.log (2 * (n : ℝ))) ≤
        2 * Real.sqrt (1 + Real.log (n : ℝ)) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hU]
    have hmul := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg v)
    have hKmul := mul_le_mul_of_nonneg_left hlog hK
    calc
      (∫ ω, Y ω ∂μ) ≤ 12 *
          (Real.sqrt (v * (1 + Real.log (2 * (n : ℝ)))) +
            K * (1 + Real.log (2 * (n : ℝ)))) := he
      _ = 12 * (Real.sqrt v * Real.sqrt (1 + Real.log (2 * (n : ℝ))) +
            K * (1 + Real.log (2 * (n : ℝ)))) := by rw [Real.sqrt_mul hv0]
      _ ≤ 24 * (Real.sqrt v * Real.sqrt (1 + Real.log (n : ℝ)) +
            K * (1 + Real.log (n : ℝ))) := by nlinarith

/-- A nonempty bounded family already forces the real bound to be nonnegative. -/
theorem expected_real_symmetric_sum_norm_le_original_bound {n : ℕ} (hn : 0 < n)
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : κ → Ω → Matrix (Fin n) (Fin n) ℝ) (hm : ∀ i, Measurable (X i))
    (hsym : ∀ i, ∀ᵐ ω ∂μ, ∀ a b, X i ω a b = X i ω b a)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0) {K : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, realMatrixOperatorNorm (X i ω) ≤ K)
    (hind : iIndepFun X μ) :
    let v : ℝ := realMatrixOperatorNorm (∑ i, ∫ ω, X i ω * X i ω ∂μ)
    Integrable (fun ω => realMatrixOperatorNorm (∑ i, X i ω)) μ ∧
      (∫ ω, realMatrixOperatorNorm (∑ i, X i ω) ∂μ) ≤
        24 * (Real.sqrt v * Real.sqrt (1 + Real.log (n : ℝ)) +
          K * (1 + Real.log (n : ℝ))) := by
  have hK : 0 ≤ K := by
    obtain ⟨ω, hω⟩ := (hb (Classical.arbitrary κ)).exists
    exact (norm_nonneg (realMatrixContinuousLinearMap _)).trans hω
  exact expected_real_symmetric_sum_norm_le hn μ X hm hsym hmean hK hb hind

end NumStability.HDP.Matrix.BernsteinExpectation
