import ComputationalMathematics.Source.RandomVectors.VectorLaws.IndependentGaussianLinearCombination.Signature

/-! sum of independent centered Gaussian variables. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- A finite sum of independent centered Gaussian variables is centered
Gaussian, with variance equal to the sum of the component variances. -/
theorem independent_gaussian_linear_combination : independent_gaussian_linear_combination_contract_type := by
  intro n Omega _ mu _ X variance hLaw hIndep
  exact
    NumStability.HDP.Scalar.SubGaussian.independentGaussianSumLaw hLaw hIndep

set_option linter.style.nameCheck false in
theorem independent_gaussian_linear_combination_contract : independent_gaussian_linear_combination_contract_type :=
  independent_gaussian_linear_combination


end NumStability.HDP.Contract
