import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropicSubGaussianNonconcentration.Signature

/-! without coordinate independence, an isotropic
sub-Gaussian vector need not have dimension-free concentration of its norm. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem isotropic_sub_gaussian_nonconcentration : isotropic_sub_gaussian_nonconcentration_contract_type :=
  NumStability.HDP.Vector.IsotropicSubGaussianNonConcentration.exists_isotropicSubGaussian_nonconcentrated

set_option linter.style.nameCheck false in
theorem isotropic_sub_gaussian_nonconcentration_contract : isotropic_sub_gaussian_nonconcentration_contract_type :=
  isotropic_sub_gaussian_nonconcentration


end NumStability.HDP.Contract
