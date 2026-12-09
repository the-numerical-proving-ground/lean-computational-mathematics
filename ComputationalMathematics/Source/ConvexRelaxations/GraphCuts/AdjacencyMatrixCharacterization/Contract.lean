import ComputationalMathematics.Source.ConvexRelaxations.GraphCuts.AdjacencyMatrixCharacterization.Signature

/-! the adjacency matrix of a finite simple graph. -/

namespace NumStability.HDP.Contract

theorem adjacency_matrix_characterization : adjacency_matrix_characterization_contract_type := by
  intro n G _
  exact ⟨G.isSymm_adjMatrix, fun i j ↦ G.adjMatrix_apply (α := ℝ) i j⟩

set_option linter.style.nameCheck false in
theorem adjacency_matrix_characterization_contract : adjacency_matrix_characterization_contract_type :=
  adjacency_matrix_characterization


end NumStability.HDP.Contract
