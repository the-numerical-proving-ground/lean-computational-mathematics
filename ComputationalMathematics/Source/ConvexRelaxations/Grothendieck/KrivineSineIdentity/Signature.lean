import ComputationalMathematics.HDP.Tensor.KrivineFeature

/-! Frozen proof-free signature for display. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def krivine_sine_identity_contract_type : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i, u i * u i) = 1 →
    (∑ i, v i * v i) = 1 →
    ⟪NumStability.HDP.Tensor.krivineLeftFeature u,
      NumStability.HDP.Tensor.krivineRightFeature v⟫_ℝ =
      Real.sin
        (NumStability.HDP.Tensor.krivineBeta * Real.pi / 2 *
          (∑ i, u i * v i))


end NumStability.HDP.Contract
