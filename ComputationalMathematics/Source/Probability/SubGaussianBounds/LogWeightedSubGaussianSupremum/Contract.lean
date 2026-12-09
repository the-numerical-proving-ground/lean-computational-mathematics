import ComputationalMathematics.Source.Probability.SubGaussianBounds.LogWeightedSubGaussianSupremum.Signature

/-! Stable wrapper for the result, first claim. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.SubGaussian

/-- first claim: a countable (possibly dependent) family of
sub-Gaussian variables has a logarithmically weighted integrable maximum. -/
theorem log_weighted_sub_gaussian_supremum :
    log_weighted_sub_gaussian_supremum_contract_type := by
  refine ⟨logWeightedMaxConstant, logWeightedMaxConstant_pos, ?_⟩
  intro Ω _ μ _ X hX hFinite
  exact ⟨ae_logWeightedAbsSup_lt_top_of_sequencePsiTwoGauge hX hFinite,
    expectation_logWeightedAbsSupReal_le_sequencePsiTwoGauge hX hFinite⟩

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem log_weighted_sub_gaussian_supremum_contract :
    log_weighted_sub_gaussian_supremum_contract_type :=
  log_weighted_sub_gaussian_supremum

end NumStability.HDP.Contract
