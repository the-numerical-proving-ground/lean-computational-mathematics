import ComputationalMathematics.Source.Probability.LimitTheorems.CentralLimit.Contract
import ComputationalMathematics.Source.Probability.Laws.BernoulliAndBinomial.Contract

/-!
# Contract: HDP

The de Moivre–Laplace specialization of the iid central limit theorem.
-/

noncomputable section

namespace NumStability.HDP.Contract

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators NNReal

/-- The exact `sqrt (N p (1-p))` normalization, indexed
by the positive sample size `N + 1`. -/
noncomputable def standardized_bernoulli_sum_normalizedSum
    {Ω : Type*} (X : ℕ → Ω → ℝ) (p : ℝ≥0) (N : ℕ) : Ω → ℝ :=
  fun ω =>
    (Real.sqrt ((N + 1 : ℝ) * p.toReal * (1 - p.toReal)))⁻¹ *
      ∑ i ∈ Finset.range (N + 1), (X i ω - p.toReal)

theorem standardized_bernoulli_sum_normalizedSum_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (p : ℝ≥0) (N : ℕ)
    (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (standardized_bernoulli_sum_normalizedSum X p N) μ := by
  unfold standardized_bernoulli_sum_normalizedSum
  apply AEMeasurable.const_mul
  exact (Finset.range (N + 1)).aemeasurable_fun_sum fun i _ =>
    (hX i).sub aemeasurable_const

/-- iid variables with Bernoulli mean and variance obey the
de Moivre–Laplace normal limit. The moment hypotheses expose exactly the two
Bernoulli identities established by `measurable_bernoulli_law_characterization`. -/
theorem standardized_bernoulli_sum
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hIndep : iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hMean : ∫ ω, X 0 ω ∂μ = p.toReal)
    (hVariance : Var[X 0; μ] = p.toReal * (1 - p.toReal)) :
    Tendsto (fun N : ℕ =>
      NumStability.HDP.Scalar.LimitTheorems.probabilityLaw
        (standardized_bernoulli_sum_normalizedSum X p N)
        (standardized_bernoulli_sum_normalizedSum_aemeasurable
          μ X p N (fun i => (hX i).aemeasurable)))
      atTop (𝓝 standard_normal_probability) := by
  have hpR0 : (0 : ℝ) < p.toReal := by exact_mod_cast hp0
  have hpR1 : p.toReal < 1 := by exact_mod_cast hp1
  have hpvar : 0 < p.toReal * (1 - p.toReal) := mul_pos hpR0 (sub_pos.mpr hpR1)
  have hσ : 0 < Real.sqrt (p.toReal * (1 - p.toReal)) :=
    Real.sqrt_pos.mpr hpvar
  have hVariance' :
      Var[X 0; μ] = (Real.sqrt (p.toReal * (1 - p.toReal))) ^ 2 := by
    rw [Real.sq_sqrt hpvar.le]
    exact hVariance
  have hclt := central_limit_weak μ X p.toReal
    (Real.sqrt (p.toReal * (1 - p.toReal))) hσ
    hX hIndep hIdent hMean hVariance'
  have hEq (N : ℕ) :
      centered_normalized_partial_sum X p.toReal
          (Real.sqrt (p.toReal * (1 - p.toReal))) (N + 1) =
        standardized_bernoulli_sum_normalizedSum X p N := by
    funext ω
    unfold centered_normalized_partial_sum standardized_bernoulli_sum_normalizedSum
    congr 2
    rw [← Real.sqrt_mul hpvar.le]
    congr 1
    push_cast
    ring
  apply hclt.congr'
  filter_upwards with N
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map
      (centered_normalized_partial_sum X p.toReal
        (Real.sqrt (p.toReal * (1 - p.toReal))) (N + 1)) μ =
    Measure.map (standardized_bernoulli_sum_normalizedSum X p N) μ
  rw [hEq N]

end NumStability.HDP.Contract
