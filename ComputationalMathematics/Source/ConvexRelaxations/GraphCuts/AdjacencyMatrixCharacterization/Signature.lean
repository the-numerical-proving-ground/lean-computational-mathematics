import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Basic.Real.Basic

/-! Frozen proof-free signature for Definition. -/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def adjacency_matrix_characterization_contract_type : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (G.adjMatrix ℝ).IsSymm ∧
    ∀ i j, G.adjMatrix ℝ i j = if G.Adj i j then 1 else 0


end NumStability.HDP.Contract
