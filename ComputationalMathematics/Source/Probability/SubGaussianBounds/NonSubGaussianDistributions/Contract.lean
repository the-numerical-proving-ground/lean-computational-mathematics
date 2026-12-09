import ComputationalMathematics.Source.Probability.SubGaussianBounds.NonSubGaussianDistributions.Signature
import ComputationalMathematics.HDP.Scalar.NonSubGaussian

/-! Stable wrapper for. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem non_sub_gaussian_distributions : non_sub_gaussian_distributions_contract_type := by
  unfold non_sub_gaussian_distributions_contract_type
  exact ⟨NumStability.HDP.Scalar.SubGaussian.poissonPsiTwoGauge_eq_top,
    NumStability.HDP.Scalar.SubGaussian.exponentialPsiTwoGauge_eq_top_of_pos,
    NumStability.HDP.Scalar.SubGaussian.paretoPsiTwoGauge_eq_top,
    NumStability.HDP.Scalar.SubGaussian.cauchyLocationScalePsiTwoGauge_eq_top⟩

end NumStability.HDP.Contract
