import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.SignCutMaximum.Signature

/-! Display: maximum cut as maximization over sign labelings. -/

namespace NumStability.HDP.Contract

theorem sign_cut_maximum : sign_cut_maximum_contract_type := by
  intro n G _
  exact ⟨NumStability.HDP.Graph.exists_signCutValue_eq_maxCut G,
    NumStability.HDP.Graph.signCutValue_le_maxCut G⟩

set_option linter.style.nameCheck false in
theorem sign_cut_maximum_contract : sign_cut_maximum_contract_type :=
  sign_cut_maximum


end NumStability.HDP.Contract
