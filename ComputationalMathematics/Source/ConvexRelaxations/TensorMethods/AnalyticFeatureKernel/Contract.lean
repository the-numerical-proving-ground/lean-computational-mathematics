import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.AnalyticFeatureKernel.Signature

/-! a globally convergent power series with nonnegative
coefficients is realized by the Hilbert sum of its scaled tensor powers. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem analytic_feature_kernel : analytic_feature_kernel_contract_type := by
  intro n f a ha hseries u v
  exact NumStability.HDP.Tensor.powerSeriesFeature_inner f a ha hseries u v

set_option linter.style.nameCheck false in
theorem analytic_feature_kernel_contract : analytic_feature_kernel_contract_type :=
  analytic_feature_kernel


end NumStability.HDP.Contract
