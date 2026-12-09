import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianKernel.Signature

/-! the Gaussian radial-basis kernel is positive semidefinite. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem gaussian_kernel :
    gaussian_kernel__contract_type := by
  intro n σ hσ
  exact NumStability.HDP.Kernel.gaussianKernel_isPositiveSemidefinite σ hσ

set_option linter.style.nameCheck false in
theorem gaussian_kernel__contract :
    gaussian_kernel__contract_type :=
  gaussian_kernel


end NumStability.HDP.Contract
