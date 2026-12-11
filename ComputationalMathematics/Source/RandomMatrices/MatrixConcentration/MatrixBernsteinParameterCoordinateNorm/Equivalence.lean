import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterCoordinateNorm.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterOperatorNorm.Signature

/-!
# Coordinate and linear-map operator norms in the matrix Bernstein parameter optimization

The coordinate formula for the operator norm equals the norm of the matrix as a continuous
linear map of Euclidean space, so the two formulations are equivalent.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixBernsteinParameterCoordinateNorm

/-- The formulation with the coordinate operator norm follows from the formulation with the
linear-map operator norm, since the two norms agree on every matrix. -/
theorem coordinate_parameter_choice_of_operator_norm
    (h : MatrixBernsteinParameterOperatorNorm.Statement.{u}) : Statement.{u} := by
  simpa only [Statement, MatrixBernsteinParameterOperatorNorm.Statement,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

/-- The formulation with the linear-map operator norm follows from the formulation with the
coordinate operator norm. -/
theorem operator_norm_parameter_choice_of_coordinate
    (h : Statement.{u}) : MatrixBernsteinParameterOperatorNorm.Statement.{u} := by
  simpa only [Statement, MatrixBernsteinParameterOperatorNorm.Statement,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

/-- The formulations with the coordinate and with the linear-map operator norm are
equivalent. -/
theorem statement_equivalence :
    Statement.{u} ↔ MatrixBernsteinParameterOperatorNorm.Statement.{u} :=
  ⟨operator_norm_parameter_choice_of_coordinate, coordinate_parameter_choice_of_operator_norm⟩

end NumStability.HDP.Contract.MatrixBernsteinParameterCoordinateNorm
