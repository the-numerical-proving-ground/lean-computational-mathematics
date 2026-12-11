import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLaplaceTransformCoordinateNorm.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLaplaceTransformOperatorNorm.Signature

/-!
# Coordinate and linear-map operator norms in the Laplace transform bound

The coordinate formula for the operator norm equals the norm of the matrix as a linear map of
Euclidean space, so the two formulations of the bound are equivalent.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixLaplaceTransformCoordinateNorm

/-- The formulation with the coordinate operator norm follows from the formulation with the
linear-map operator norm. -/
theorem coordinate_laplace_of_operator_norm (h : MatrixLaplaceTransformOperatorNorm.matrixLaplaceTransformStatement.{u}) :
    Statement.{u} := by
  simpa only [Statement, MatrixLaplaceTransformOperatorNorm.matrixLaplaceTransformStatement,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

/-- The formulation with the linear-map operator norm follows from the formulation with the
coordinate operator norm. -/
theorem operator_norm_laplace_of_coordinate (h : Statement.{u}) :
    MatrixLaplaceTransformOperatorNorm.matrixLaplaceTransformStatement.{u} := by
  simpa only [Statement, MatrixLaplaceTransformOperatorNorm.matrixLaplaceTransformStatement,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

/-- The formulations with the coordinate and with the linear-map operator norm are
equivalent. -/
theorem statement_equivalence :
    Statement.{u} ↔ MatrixLaplaceTransformOperatorNorm.matrixLaplaceTransformStatement.{u} :=
  ⟨operator_norm_laplace_of_coordinate, coordinate_laplace_of_operator_norm⟩

end NumStability.HDP.Contract.MatrixLaplaceTransformCoordinateNorm
