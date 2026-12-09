import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubExponentialVarianceControl.Signature
import ComputationalMathematics.Source.Probability.Sums.BoundedBernsteinVarianceControl.Contract

/-! Effective-domain deduction requested by. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.IndependentSums.Bernstein

theorem sub_exponential_variance_control_effectiveDomain :
    sub_exponential_variance_control_effectiveDomain_contract_type := by
  classical
  intro ι Ω _ _ μ _ X K hne hMeas hCenter hBound hIndep hEx
  dsimp only
  set σ2 : ℝ := ∑ i, ∫ ω, X i ω ^ 2 ∂μ with hσ2
  have hKnonneg : 0 ≤ K := by
    obtain ⟨i, _⟩ := hne
    obtain ⟨ω, hω⟩ := (hBound i).exists
    exact (abs_nonneg (X i ω)).trans hω
  intro t ht
  set D : ℝ := σ2 + K * t / 3 with hD
  refine ⟨?_, ?_⟩
  · intro hDpos
    by_cases hKzero : K = 0
    · have hEffective := bounded_bernstein_variance_control_effectiveDomain
        hne hMeas hCenter hBound hIndep ht
      exact hEffective.1 hDpos
    · have hKpos : 0 < K := lt_of_le_of_ne hKnonneg (Ne.symm hKzero)
      have htail := bernsteinBoundedTailOfMGFBound
        hKpos hMeas hCenter hBound hIndep hEx ht
      simpa [σ2, D] using htail
  · intro hDzero
    have hEffective := bounded_bernstein_variance_control_effectiveDomain
      hne hMeas hCenter hBound hIndep ht
    exact (by simpa [σ2, D] using hEffective.2 hDzero)

end NumStability.HDP.Contract
