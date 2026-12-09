import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.GramSemidefiniteEquivalence.Signature

/-! equivalence of the unit-vector and Gram-matrix SDPs. -/

namespace NumStability.HDP.Contract

theorem gram_semidefinite_equivalence : gram_semidefinite_equivalence_contract_type := by
  intro n _ A _
  constructor
  · intro X
    exact ⟨NumStability.HDP.Optimization.unitVectorGram_isCorrelationMatrix X,
      NumStability.HDP.Optimization.semidefiniteQuadraticValue_unitVectorGram A X⟩
  · intro M hM
    obtain ⟨X, hX⟩ :=
      NumStability.HDP.Optimization.exists_unitVectorFamily_gram_eq hM
    refine ⟨X, hX, ?_⟩
    rw [← hX]
    exact NumStability.HDP.Optimization.semidefiniteQuadraticValue_unitVectorGram A X

set_option linter.style.nameCheck false in
theorem gram_semidefinite_equivalence_contract : gram_semidefinite_equivalence_contract_type :=
  gram_semidefinite_equivalence


end NumStability.HDP.Contract
