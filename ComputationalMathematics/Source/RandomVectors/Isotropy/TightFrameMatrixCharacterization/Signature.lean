import ComputationalMathematics.HDP.Vector.Frame

/-! Frozen contract signature for. -/

noncomputable section

open scoped BigOperators

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def tight_frame_matrix_characterization_contract_type : Prop :=
  ∀ {N n : ℕ} (u : Fin N → Fin n → ℝ) (A : ℝ),
    0 < A →
      (NumStability.HDP.Vector.Frame.IsTightFrame u A ↔
        ∑ i, Matrix.vecMulVec (u i) (u i) =
          A • (1 : Matrix (Fin n) (Fin n) ℝ))


end NumStability.HDP.Contract
