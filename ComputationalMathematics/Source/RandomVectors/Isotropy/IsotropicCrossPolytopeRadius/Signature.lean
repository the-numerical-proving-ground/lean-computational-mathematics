import ComputationalMathematics.HDP.Vector.L1BallMoments

/-! Frozen proof-free signature for. -/

noncomputable section

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def isotropic_cross_polytope_radius_contract_type : Prop :=
  ∃ r : ℕ → ℝ,
    (∀ n : ℕ, 0 < n → (n : ℝ) / 2 ≤ r n ∧ r n ≤ 2 * n) ∧
    ∀ n : ℕ, 0 < n →
      NumStability.HDP.Vector.Isotropy.IsIsotropic
        (NumStability.HDP.Vector.L1Ball.uniformMeasure n (r n))
        (fun i x ↦ x i)


end NumStability.HDP.Contract
