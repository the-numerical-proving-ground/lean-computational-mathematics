import ComputationalMathematics.Source.RandomVectors.VectorLaws.FiniteSupportSubGaussian.Signature

/-! every finite-support random-vector distribution is
sub-Gaussian. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem finite_support_subgaussian :
    finite_support_subgaussian__contract_type := by
  intro Ω _ n μ _ X hMeas hRange
  exact NumStability.HDP.Vector.SubGaussian.finiteSupport_vectorSubGaussian
    hMeas hRange

set_option linter.style.nameCheck false in
theorem finite_support_subgaussian__contract :
    finite_support_subgaussian__contract_type :=
  finite_support_subgaussian


end NumStability.HDP.Contract
