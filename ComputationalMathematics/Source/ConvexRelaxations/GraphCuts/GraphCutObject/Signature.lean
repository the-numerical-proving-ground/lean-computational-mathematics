import ComputationalMathematics.HDP.Graph.MaxCut

/-! Frozen proof-free signature for Definition. -/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def graph_cut_object_contract_type : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → G.Adj v u) ∧
    (∀ v, ¬ G.Adj v v) ∧
    (∀ u v, s(u, v) ∈ G.edgeFinset ↔ G.Adj u v) ∧
    ∃ S : Finset V,
      NumStability.HDP.Graph.cutSize G S = NumStability.HDP.Graph.maxCut G ∧
      ∀ T : Finset V,
        NumStability.HDP.Graph.cutSize G T ≤ NumStability.HDP.Graph.maxCut G


end NumStability.HDP.Contract
