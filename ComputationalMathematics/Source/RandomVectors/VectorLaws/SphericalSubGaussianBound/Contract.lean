import ComputationalMathematics.Source.RandomVectors.VectorLaws.SphericalSubGaussianBound.Signature

/-! the uniform law on the sphere of radius `sqrt n` is
sub-Gaussian with a dimension-free vector `psi_2` norm. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem spherical_sub_gaussian_bound : spherical_sub_gaussian_bound_contract_type :=
  NumStability.HDP.Vector.Spherical.sphericalVector_isSubGaussian_psiTwoNorm_le

set_option linter.style.nameCheck false in
theorem spherical_sub_gaussian_bound_contract : spherical_sub_gaussian_bound_contract_type :=
  spherical_sub_gaussian_bound


end NumStability.HDP.Contract
