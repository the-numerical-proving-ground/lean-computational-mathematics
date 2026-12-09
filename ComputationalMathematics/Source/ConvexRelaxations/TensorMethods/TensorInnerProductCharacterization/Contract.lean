import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.TensorInnerProductCharacterization.Signature

/-! finite tensors are multidimensional real arrays with
the canonical entrywise inner product. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem tensor_inner_product_characterization : tensor_inner_product_characterization_contract_type := by
  intro k n A B
  exact NumStability.HDP.Tensor.inner_eq_sum A B

set_option linter.style.nameCheck false in
theorem tensor_inner_product_characterization_contract : tensor_inner_product_characterization_contract_type :=
  tensor_inner_product_characterization


end NumStability.HDP.Contract
