import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Frozen contract for the Young inequality used in. -/

namespace NumStability.HDP.Contract

def young_contract_type : Prop :=
  ∀ a b : Real, a * b ≤ a ^ 2 / 2 + b ^ 2 / 2

end NumStability.HDP.Contract
