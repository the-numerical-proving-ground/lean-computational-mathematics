import ComputationalMathematics.HDP.Scalar.IndependentSums.Hoeffding

/-! Stable forwarding declaration for exponential Markov. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NumStability.HDP.Contract

/-- the one-sided exponential Markov bound at a positive
Laplace parameter. -/
theorem exponential_markov
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} (hS : Measurable S)
    {lam t : ℝ} (hlam : 0 < lam)
    (hExp : Integrable (fun ω => Real.exp (lam * S ω)) μ) :
    (μ.real (S ⁻¹' Set.Ici t) =
        μ.real ((fun ω => Real.exp (lam * S ω)) ⁻¹' Set.Ici (Real.exp (lam * t)))) ∧
      (μ.real (S ⁻¹' Set.Ici t) ≤
        Real.exp (-(lam * t)) * (∫ ω, Real.exp (lam * S ω) ∂μ)) := by
  constructor
  · congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Real.exp_le_exp]
    constructor <;> intro h <;> nlinarith
  · exact
      NumStability.HDP.Scalar.IndependentSums.Hoeffding.exponentialMarkovUpper
        hS hlam hExp

theorem positive_parameter_exponential_markov_bound
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} (hS : Measurable S)
    {lam t : ℝ} (hlam : 0 < lam)
    (hExp : Integrable (fun ω => Real.exp (lam * S ω)) μ)
    (hExpNeg : Integrable (fun ω => Real.exp (lam * (-S ω))) μ) :
    (μ.real (S ⁻¹' Set.Ici t) ≤
        Real.exp (-(lam * t)) *
          (∫ ω, Real.exp (lam * S ω) ∂μ)) ∧
      (μ.real ((fun ω => -S ω) ⁻¹' Set.Ici t) ≤
        Real.exp (-(lam * t)) *
          (∫ ω, Real.exp (lam * (-S ω)) ∂μ)) :=
  NumStability.HDP.Scalar.IndependentSums.Hoeffding.exponentialMarkov
    hS hlam hExp hExpNeg

end NumStability.HDP.Contract
