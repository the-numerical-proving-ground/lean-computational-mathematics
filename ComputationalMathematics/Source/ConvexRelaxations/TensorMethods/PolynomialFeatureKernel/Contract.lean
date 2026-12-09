import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.PolynomialFeatureKernel.Signature

/-! every finite polynomial with nonnegative coefficients is
realized by the inner product of a finite direct sum of tensor powers. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem polynomial_feature_kernel : polynomial_feature_kernel_contract_type := by
  intro n d a ha u v
  exact NumStability.HDP.Tensor.polynomialFeature_inner a ha u v

set_option linter.style.nameCheck false in
theorem polynomial_feature_kernel_contract : polynomial_feature_kernel_contract_type :=
  polynomial_feature_kernel


end NumStability.HDP.Contract
