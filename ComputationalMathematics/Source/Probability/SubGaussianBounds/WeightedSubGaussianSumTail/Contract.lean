import ComputationalMathematics.Source.Probability.SubGaussianBounds.WeightedSubGaussianSumTail.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Stable forwarding module for. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem weighted_sub_gaussian_sum_tail_contract
    : weighted_sub_gaussian_sum_tail_contract_type := by
  exact NumStability.HDP.Contract.weighted_subgaussian_sum_tail_bound

end NumStability.HDP.Contract
