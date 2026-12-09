import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianLawByMarginals.Signature

/-! characterization by one-dimensional Gaussian marginals. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

/-- A finite-dimensional real random vector is multivariate Gaussian if and
only if every one-dimensional inner-product marginal is Gaussian. -/
theorem gaussian_law_by_marginals : gaussian_law_by_marginals_contract_type := by
  intro n Omega _ mu X hX
  exact NumStability.HDP.Vector.Gaussian.hasGaussianLaw_iff_inner_marginals hX

set_option linter.style.nameCheck false in
theorem gaussian_law_by_marginals_contract : gaussian_law_by_marginals_contract_type :=
  gaussian_law_by_marginals


end NumStability.HDP.Contract
