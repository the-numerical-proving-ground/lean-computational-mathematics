import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.UnitVectorQuadraticMaximum.Signature

/-! Display: quadratic optimization over Euclidean unit vectors. -/

namespace NumStability.HDP.Contract

theorem unit_vector_quadratic_maximum : unit_vector_quadratic_maximum_contract_type := by
  intro n _ A _
  obtain ⟨X, hX⟩ :=
    NumStability.HDP.Optimization.exists_vectorQuadraticValue_eq_maximum A
  exact ⟨X, hX, NumStability.HDP.Optimization.vectorQuadraticValue_le_maximum A⟩

set_option linter.style.nameCheck false in
theorem unit_vector_quadratic_maximum_contract : unit_vector_quadratic_maximum_contract_type :=
  unit_vector_quadratic_maximum


end NumStability.HDP.Contract
