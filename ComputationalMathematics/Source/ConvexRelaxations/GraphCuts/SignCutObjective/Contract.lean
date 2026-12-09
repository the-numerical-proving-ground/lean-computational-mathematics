import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.SignCutObjective.Signature

/-! Display: the adjacency-matrix formula for a labeled graph cut. -/

namespace NumStability.HDP.Contract

theorem sign_cut_objective : sign_cut_objective_contract_type := by
  intro n G _ x
  have hrestricted := NumStability.HDP.Graph.signCutValue_eq_half_sum_opposite G x
  exact ⟨(NumStability.HDP.Graph.signCutValue_eq_cutSize_positiveVertices G x).symm.trans
      hrestricted,
    hrestricted.symm, rfl⟩

set_option linter.style.nameCheck false in
theorem sign_cut_objective_contract : sign_cut_objective_contract_type :=
  sign_cut_objective


end NumStability.HDP.Contract
