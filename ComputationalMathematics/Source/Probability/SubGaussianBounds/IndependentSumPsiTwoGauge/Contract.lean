import ComputationalMathematics.Source.Probability.SubGaussianBounds.IndependentSumPsiTwoGauge.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Stable contract module for the finite independent
    sub-Gaussian sum proposition. -/

namespace NumStability.HDP.Contract

theorem independent_sum_psi_two_gauge_contract
    : independent_sum_psi_two_gauge_contract_type := by
  simpa [independent_sum_psi_two_gauge_contract_type] using
    NumStability.HDP.Contract.independent_sum_psi_two_gauge_bound

end NumStability.HDP.Contract
