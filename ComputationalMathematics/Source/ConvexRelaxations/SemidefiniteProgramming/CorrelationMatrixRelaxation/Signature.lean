import ComputationalMathematics.HDP.Optimization.SemidefiniteRelaxation
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Frozen proof-free signature for display. -/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def correlation_matrix_relaxation_contract_type : Prop :=
  ∀ {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ((∀ X : NumStability.HDP.Optimization.UnitVectorFamily n,
        NumStability.HDP.Optimization.IsCorrelationMatrix
            (NumStability.HDP.Optimization.unitVectorGram X) ∧
          NumStability.HDP.Optimization.semidefiniteQuadraticValue A
              (NumStability.HDP.Optimization.unitVectorGram X) =
            NumStability.HDP.Optimization.vectorQuadraticValue A X) ∧
      (∀ M : Matrix (Fin n) (Fin n) ℝ,
        NumStability.HDP.Optimization.IsCorrelationMatrix M →
          ∃ X : NumStability.HDP.Optimization.UnitVectorFamily n,
            NumStability.HDP.Optimization.unitVectorGram X = M ∧
            NumStability.HDP.Optimization.semidefiniteQuadraticValue A M =
              NumStability.HDP.Optimization.vectorQuadraticValue A X)) ∧
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
        NumStability.HDP.Optimization.IsCorrelationMatrix M ∧
        NumStability.HDP.Optimization.semidefiniteQuadraticValue A M =
          NumStability.HDP.Optimization.semidefiniteQuadraticMaximum A ∧
        ∀ N : Matrix (Fin n) (Fin n) ℝ,
          NumStability.HDP.Optimization.IsCorrelationMatrix N →
            NumStability.HDP.Optimization.semidefiniteQuadraticValue A N ≤
              NumStability.HDP.Optimization.semidefiniteQuadraticMaximum A


end NumStability.HDP.Contract
