import ComputationalMathematics.Source.Probability.SubGaussianBounds.SubGaussianMaximumExpectation.Signature

/-! Stable wrapper for the result, second claim. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubGaussian

/-- second claim: the expected maximum of the first `N`
members of a possibly dependent sub-Gaussian sequence is bounded by its common
scale times `sqrt (log N)`. -/
theorem sub_gaussian_maximum_expectation :
    sub_gaussian_maximum_expectation_contract_type := by
  refine ⟨finiteMaxLogConstant, finiteMaxLogConstant_pos, ?_⟩
  intro Ω _ μ _ X N hX hFinite hN
  exact expectation_prefixAbsSupReal_le_sequencePsiTwoGauge_sqrt_log
    hX hFinite hN

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem sub_gaussian_maximum_expectation_contract :
    sub_gaussian_maximum_expectation_contract_type :=
  sub_gaussian_maximum_expectation

end NumStability.HDP.Contract
