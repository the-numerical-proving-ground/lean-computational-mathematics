import ComputationalMathematics.HDP.Convex.Body

/-! Frozen signature for the convex-body definition in. -/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def convex_body_def__contract_type : Prop :=
  ∀ (n : ℕ) (K : Set (Fin n → ℝ)),
    NumStability.HDP.Convex.IsConvexBody K ↔
      Convex ℝ K ∧ Bornology.IsBounded K ∧ (interior K).Nonempty


end NumStability.HDP.Contract
