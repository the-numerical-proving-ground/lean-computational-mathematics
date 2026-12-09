import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.TensorPowerInnerProducts.Signature

/-! the inner product of two rank-one tensor powers is
the corresponding vector inner product raised to that power. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem tensor_power_inner_products : tensor_power_inner_products_contract_type := by
  intro n u v k
  exact NumStability.HDP.Tensor.inner_power_power u v k

set_option linter.style.nameCheck false in
theorem tensor_power_inner_products_contract : tensor_power_inner_products_contract_type :=
  tensor_power_inner_products


end NumStability.HDP.Contract
