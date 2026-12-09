import ComputationalMathematics.Source.RandomVectors.Geometry.MinimizationSDP.Signature

/-! minimization is maximization of the negated objective. -/

namespace NumStability.HDP.Contract

theorem minimization_sdp :
    minimization_sdp__contract_type := by
  intro n m P
  exact ⟨P.negateObjective_feasible_iff,
    P.negateObjective_value,
    P.isMaximizer_negateObjective_iff_isMinimizer⟩

set_option linter.style.nameCheck false in
theorem minimization_sdp__contract :
    minimization_sdp__contract_type :=
  minimization_sdp


end NumStability.HDP.Contract
