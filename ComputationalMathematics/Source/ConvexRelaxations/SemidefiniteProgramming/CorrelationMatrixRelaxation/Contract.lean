import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.CorrelationMatrixRelaxation.Signature
import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.GramSemidefiniteEquivalence.Contract

/-! Display: the correlation-matrix semidefinite program. -/

namespace NumStability.HDP.Contract

theorem correlation_matrix_relaxation : correlation_matrix_relaxation_contract_type := by
  intro n _ A hA
  refine ⟨gram_semidefinite_equivalence A hA, ?_⟩
  obtain ⟨M, hM, hvalue⟩ :=
    NumStability.HDP.Optimization.exists_semidefiniteQuadraticValue_eq_maximum A
  exact ⟨M, hM, hvalue, fun N hN ↦
    NumStability.HDP.Optimization.semidefiniteQuadraticValue_le_vectorMaximum A N hN⟩

set_option linter.style.nameCheck false in
theorem correlation_matrix_relaxation_contract : correlation_matrix_relaxation_contract_type :=
  correlation_matrix_relaxation


end NumStability.HDP.Contract
