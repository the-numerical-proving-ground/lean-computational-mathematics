import ComputationalMathematics.Source.Probability.Inequalities.YoungInequality.Signature

/-! Stable source contract for the Young inequality in. -/

namespace NumStability.HDP.Contract

/-- The Young inequality in the proof of. -/
theorem young_exact :
    ∀ a b : Real, a * b ≤ a ^ 2 / 2 + b ^ 2 / 2 := by
  intro a b
  nlinarith [sq_nonneg (a - b)]

theorem young_contract :
    young_contract_type :=
  young_exact

end NumStability.HDP.Contract
