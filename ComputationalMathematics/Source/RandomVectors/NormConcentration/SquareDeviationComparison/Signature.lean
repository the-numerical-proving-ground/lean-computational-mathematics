import Mathlib.Basic.Real.Basic

/-! Frozen proof-free signature for. -/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def square_deviation_comparison_contract_type : Prop :=
  ∀ {z δ : ℝ},
    0 ≤ z →
      0 ≤ δ →
        δ ≤ |z - 1| →
          max δ (δ ^ 2) ≤ |z ^ 2 - 1|


end NumStability.HDP.Contract
