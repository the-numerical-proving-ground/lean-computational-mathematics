import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterCoordinateOperatorNorm.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterBochnerExpectation.Signature

/-!
# Coordinate and linear-map operator norms in the Ahlswede–Winter bound

The coordinate formula `realMatrixCoordinateOperatorNorm` equals the norm of the matrix as a
linear map of Euclidean space for every matrix, so the two formulations of the bound are
equivalent.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.AhlswedeWinterCoordinateOperatorNorm

theorem coordinate_of_operator_norm (h : AhlswedeWinterBochnerExpectation.Statement.{u}) : Statement.{u} := by
  simpa only [Statement, AhlswedeWinterBochnerExpectation.Statement,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

theorem operator_norm_of_coordinate (h : Statement.{u}) : AhlswedeWinterBochnerExpectation.Statement.{u} := by
  simpa only [Statement, AhlswedeWinterBochnerExpectation.Statement,
    NumStability.realMatrixCoordinateOperatorNorm_eq] using h

theorem statement_equivalence : Statement.{u} ↔ AhlswedeWinterBochnerExpectation.Statement.{u} :=
  ⟨operator_norm_of_coordinate, coordinate_of_operator_norm⟩

end NumStability.HDP.Contract.AhlswedeWinterCoordinateOperatorNorm
