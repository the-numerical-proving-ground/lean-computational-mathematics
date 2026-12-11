import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMGFCoordinateNorm.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMGFOperatorNorm.Signature

/-!
# Coordinate and linear-map operator norms in the matrix log-MGF bound

The largest eigenvalue and the matrix exponential are defined identically in both formulations,
and the coordinate formula for the operator norm equals the norm of the matrix as a linear map
of Euclidean space, so the two formulations are equivalent.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixLogMGFCoordinateNorm

theorem coordinate_of_operator_norm (h : MatrixLogMGFOperatorNorm.matrixLogMGFStatement.{u}) :
    matrixLogMGFStatement.{u} := by
  simpa only [matrixLogMGFStatement, MatrixLogMGFOperatorNorm.matrixLogMGFStatement,
    matrixExp, MatrixLogMGFOperatorNorm.matrixExp, largestEigenvalue, MatrixLogMGFOperatorNorm.largestEigenvalue,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

theorem operator_norm_of_coordinate (h : matrixLogMGFStatement.{u}) :
    MatrixLogMGFOperatorNorm.matrixLogMGFStatement.{u} := by
  simpa only [matrixLogMGFStatement, MatrixLogMGFOperatorNorm.matrixLogMGFStatement,
    matrixExp, MatrixLogMGFOperatorNorm.matrixExp, largestEigenvalue, MatrixLogMGFOperatorNorm.largestEigenvalue,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

theorem statement_equivalence :
    matrixLogMGFStatement.{u} ↔ MatrixLogMGFOperatorNorm.matrixLogMGFStatement.{u} :=
  ⟨operator_norm_of_coordinate, coordinate_of_operator_norm⟩

end NumStability.HDP.Contract.MatrixLogMGFCoordinateNorm
