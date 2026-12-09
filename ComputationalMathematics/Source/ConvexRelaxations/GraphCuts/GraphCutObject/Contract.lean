import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.GraphCutObject.Signature

/-! the maximum cut of a finite simple graph. -/

namespace NumStability.HDP.Contract

theorem graph_cut_object : graph_cut_object_contract_type := by
  intro V _ _ G _
  obtain ⟨S, hS⟩ := NumStability.HDP.Graph.exists_cutSize_eq_maxCut G
  exact ⟨fun _ _ h ↦ G.adj_symm h, fun v ↦ G.irrefl,
    fun u v ↦ by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet], S, hS,
    NumStability.HDP.Graph.cutSize_le_maxCut G⟩

set_option linter.style.nameCheck false in
theorem graph_cut_object_contract : graph_cut_object_contract_type :=
  graph_cut_object


end NumStability.HDP.Contract
