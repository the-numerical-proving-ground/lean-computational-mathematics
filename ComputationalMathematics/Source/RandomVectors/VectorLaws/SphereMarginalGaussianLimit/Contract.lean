import ComputationalMathematics.Source.RandomVectors.VectorLaws.SphereMarginalGaussianLimit.Signature

/-! Remark 3.4.8: one-dimensional marginals of the uniform law on
`√n Sⁿ⁻¹` converge in distribution to the standard normal law. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem sphere_marginal_gaussian_limit : sphere_marginal_gaussian_limit_contract_type :=
  NumStability.HDP.Vector.Spherical.ProjectiveLimit.tendsto_sphericalMarginalProbabilityMeasure

set_option linter.style.nameCheck false in
theorem sphere_marginal_gaussian_limit_contract : sphere_marginal_gaussian_limit_contract_type :=
  sphere_marginal_gaussian_limit


end NumStability.HDP.Contract
