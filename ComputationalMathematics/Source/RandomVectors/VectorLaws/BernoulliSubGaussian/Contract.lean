import ComputationalMathematics.Source.RandomVectors.VectorLaws.BernoulliSubGaussian.Signature

/-! the multivariate symmetric Bernoulli distribution is
sub-Gaussian with a dimension-free vector `ψ₂` norm. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem bernoulli_subgaussian :
    bernoulli_subgaussian__contract_type :=
  NumStability.HDP.Vector.Bernoulli.discreteCube_isSubGaussian_psiTwoNorm_le

set_option linter.style.nameCheck false in
theorem bernoulli_subgaussian__contract :
    bernoulli_subgaussian__contract_type :=
  bernoulli_subgaussian


end NumStability.HDP.Contract
