import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.BoundedCenteredSumExpectation.Signature
import ComputationalMathematics.HDP.Probability.IndependentScalarMoments

/-!
# Proof of the expectation bound for a sum of independent centered random variables

The almost sure bound gives square integrability. The statement is
`IndependentScalarMoments.momentChain_of_ae_bound`: the variance of a sum of independent
centered variables is the sum of the variances, and `𝔼 |Z| ≤ √(𝔼 Z²)`.
-/
noncomputable section
namespace NumStability.HDP.Contract

/-- `𝔼 |∑ᵢ Xᵢ| ≤ √(∑ᵢ 𝔼 Xᵢ²)` for bounded, independent, centered real random variables. -/
theorem bounded_centered_sum_expectation : boundedCenteredSumExpectationStatement := by
  intro N Ω _ μ _ X K hMeas hIndep hCenter hBound
  exact NumStability.HDP.Probability.IndependentScalarMoments.momentChain_of_ae_bound
    μ X K hMeas hIndep hCenter hBound

end NumStability.HDP.Contract
