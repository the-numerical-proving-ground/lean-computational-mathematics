import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubGaussianToSubExponential.Signature

/-! Stable wrapper for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- canonical sub-exponential variables and the exact
positive-rate exponential-law scales in the statement normalization. -/
theorem sub_gaussian_to_sub_exponential :
    sub_gaussian_to_sub_exponential_contract_type := by
  refine ⟨NumStability.HDP.Scalar.SubGaussian.property_to_subExponentialMoment,
    ?_, ?_, ?_⟩
  · intro Ω _ μ X hX
    exact ⟨
      NumStability.HDP.Scalar.SubExponential.psiOneGauge_sq_lt_top_iff hX,
      NumStability.HDP.Scalar.SubExponential.psiOneGauge_sq_eq_psiTwoGauge_sq hX⟩
  · intro lambda hlambda
    exact ⟨
      NumStability.HDP.Scalar.SubExponentialExamples.integral_id_expMeasure hlambda,
      NumStability.HDP.Scalar.SubExponentialExamples.variance_id_expMeasure hlambda,
      NumStability.HDP.Scalar.SubExponentialExamples.psiOneGauge_id_expMeasure hlambda⟩
  · exact
      NumStability.HDP.Scalar.SubExponentialExamples.psiOneGauge_id_poissonRealLaw_lt_top

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem sub_gaussian_to_sub_exponential_contract :
    sub_gaussian_to_sub_exponential_contract_type :=
  sub_gaussian_to_sub_exponential

end NumStability.HDP.Contract
