import ComputationalMathematics.Source.RandomVectors.Geometry.StandardScore.Signature

/-! contract for scalar standardization in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a positive-variance real random variable
can be translated and dilated to have zero mean and unit variance. -/
theorem standard_score :
    standard_score__contract_type := by
  intro Ω _ μ _ X hX hVar
  exact ⟨rfl,
    NumStability.HDP.Scalar.Standardization.integral_standardScore hX,
    NumStability.HDP.Scalar.Standardization.variance_standardScore hX hVar⟩

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen standard-score signature. -/
theorem standard_score__contract :
    standard_score__contract_type :=
  standard_score


end NumStability.HDP.Contract
