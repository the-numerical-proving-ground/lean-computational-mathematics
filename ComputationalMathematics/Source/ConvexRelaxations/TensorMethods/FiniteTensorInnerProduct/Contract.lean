import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.FiniteTensorInnerProduct.Signature

/-! Display: the canonical tensor inner product is the sum of the
entrywise products over all multi-indices. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem finite_tensor_inner_product : finite_tensor_inner_product_contract_type := by
  intro k n A B
  exact NumStability.HDP.Tensor.inner_eq_sum A B

set_option linter.style.nameCheck false in
theorem finite_tensor_inner_product_contract : finite_tensor_inner_product_contract_type :=
  finite_tensor_inner_product


end NumStability.HDP.Contract
