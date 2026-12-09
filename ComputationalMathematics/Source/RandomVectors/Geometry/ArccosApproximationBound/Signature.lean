import ComputationalMathematics.HDP.Graph.ArccosBound

/-! Frozen proof-free signature for display. -/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def arccos_approximation_bound_contract_type : Prop :=
  ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 →
    (1 - 2 / Real.pi * Real.arcsin t = 2 / Real.pi * Real.arccos t) ∧
      (0.878 : ℝ) * (1 - t) ≤ 2 / Real.pi * Real.arccos t


end NumStability.HDP.Contract
