import ComputationalMathematics.Source.Probability.SubGaussianBounds.SubGaussianSampleMeanTail.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Stable forwarding module for. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem sub_gaussian_sample_mean_tail_contract
    : sub_gaussian_sample_mean_tail_contract_type := by
  exact NumStability.HDP.Contract.subgaussian_sample_mean_tail_bound

end NumStability.HDP.Contract
