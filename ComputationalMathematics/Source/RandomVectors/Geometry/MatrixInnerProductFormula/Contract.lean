import ComputationalMathematics.Source.RandomVectors.Geometry.MatrixInnerProductFormula.Signature

/-! Display: the canonical matrix inner product as a trace and entrywise sum. -/

namespace NumStability.HDP.Contract

theorem matrix_inner_product_formula : matrix_inner_product_formula_contract_type := by
  intro n A X
  constructor
  · exact (NumStability.HDP.Tensor.trace_transpose_mul_eq_sum A X).symm
  · rfl

set_option linter.style.nameCheck false in
theorem matrix_inner_product_formula_contract : matrix_inner_product_formula_contract_type :=
  matrix_inner_product_formula


end NumStability.HDP.Contract
