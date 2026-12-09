import ComputationalMathematics.HDP.Graph.GaussianHyperplaneExpectation

/-! Frozen proof-free signature for. -/

noncomputable section

open scoped InnerProductSpace

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def hyperplane_opposite_sign_probability_contract_type : Prop :=
  ∀ (n : ℕ) (u v : EuclideanSpace ℝ (Fin n)),
    ‖u‖ = 1 → ‖v‖ = 1 →
      NumStability.HDP.Graph.gaussianHyperplaneOppositeProbability u v =
        Real.arccos ⟪u, v⟫_ℝ / Real.pi


end NumStability.HDP.Contract
