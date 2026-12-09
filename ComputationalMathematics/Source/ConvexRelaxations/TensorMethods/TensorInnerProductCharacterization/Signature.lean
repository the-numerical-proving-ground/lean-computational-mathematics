import ComputationalMathematics.HDP.Tensor.Finite

/-! Frozen proof-free signature for. -/

noncomputable section

open scoped BigOperators

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def tensor_inner_product_characterization_contract_type : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ)
    (A B : NumStability.HDP.Tensor.FiniteTensor n),
    NumStability.HDP.Tensor.inner A B = ∑ i, A i * B i


end NumStability.HDP.Contract
