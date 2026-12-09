import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.BipartiteGramRelaxation.Signature

/-! the bipartite unit-vector optimization is exactly its
factor-half block correlation-matrix SDP. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

theorem bipartite_gram_relaxation : bipartite_gram_relaxation_contract_type := by
  intro m n A
  constructor
  · intro k X Y hX hY
    refine ⟨bipartiteUnitGram X Y,
      bipartiteUnitGram_isCorrelationMatrixOn X Y hX hY, rfl, ?_⟩
    exact bipartiteSemidefiniteValue_unitGram A X Y
  · intro M hM
    obtain ⟨X, Y, hX, hY, hgram⟩ :=
      exists_bipartite_unit_families_gram_eq hM
    refine ⟨X, Y, hX, hY, hgram, ?_⟩
    rw [← hgram]
    exact bipartiteSemidefiniteValue_unitGram A X Y

set_option linter.style.nameCheck false in
theorem bipartite_gram_relaxation_contract : bipartite_gram_relaxation_contract_type :=
  bipartite_gram_relaxation


end NumStability.HDP.Contract
