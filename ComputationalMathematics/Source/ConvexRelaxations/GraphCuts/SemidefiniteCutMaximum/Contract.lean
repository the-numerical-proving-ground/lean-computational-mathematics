import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.SemidefiniteCutMaximum.Signature

/-! Display: the attained unit-vector semidefinite relaxation of maximum cut. -/

namespace NumStability.HDP.Contract

theorem semidefinite_cut_maximum : semidefinite_cut_maximum_contract_type := by
  intro n G _
  obtain ⟨X, hX⟩ :=
    NumStability.HDP.Graph.exists_maxCutSemidefiniteValue_eq_optimalValue
      (G.adjMatrix ℝ)
  exact ⟨X, hX,
    NumStability.HDP.Graph.maxCutSemidefiniteValue_le_optimalValue (G.adjMatrix ℝ)⟩

set_option linter.style.nameCheck false in
theorem semidefinite_cut_maximum_contract : semidefinite_cut_maximum_contract_type :=
  semidefinite_cut_maximum


end NumStability.HDP.Contract
