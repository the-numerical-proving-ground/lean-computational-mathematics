import ComputationalMathematics.HDP.Optimization.SemidefiniteProgram
import ComputationalMathematics.HDP.Tensor.Specializations

/-! Frozen proof-free signature for display. -/

namespace NumStability.HDP.Contract

open scoped BigOperators

set_option linter.style.nameCheck false in
def matrix_inner_product_formula_contract_type : Prop :=
  ∀ {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ),
    NumStability.HDP.Optimization.matrixInner A X =
        Matrix.trace (A.transpose * X) ∧
      NumStability.HDP.Optimization.matrixInner A X =
        ∑ i, ∑ j, A i j * X i j


end NumStability.HDP.Contract
