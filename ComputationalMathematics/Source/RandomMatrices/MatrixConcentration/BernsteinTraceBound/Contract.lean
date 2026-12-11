import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.BernsteinTraceBound.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.BernsteinTraceBoundOperatorNorm.Contract

/-!
# Proof of the matrix Bernstein trace bound

The coordinate formula for the operator norm agrees with the norm of the matrix as a linear
map of Euclidean space, so the trace chain follows from its formulation with that norm.
-/

universe u

namespace NumStability.HDP.Contract.BernsteinTraceBound

theorem statement_iff_alternative :
    bernsteinTraceBoundStatement.{u} ↔
      BernsteinTraceBoundOperatorNorm.bernsteinTraceBoundStatement.{u} := by
  simp only [bernsteinTraceBoundStatement,
    BernsteinTraceBoundOperatorNorm.bernsteinTraceBoundStatement,
    NumStability.realMatrixCoordinateOperatorNorm_eq]

theorem contract : bernsteinTraceBoundStatement.{u} :=
  statement_iff_alternative.mpr BernsteinTraceBoundOperatorNorm.contract

end NumStability.HDP.Contract.BernsteinTraceBound
