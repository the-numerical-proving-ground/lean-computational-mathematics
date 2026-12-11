import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMGFCoordinateNorm.Equivalence
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMGFOperatorNorm.Contract

/-!
# Proof of the matrix log-MGF bound with the coordinate operator norm

The bound follows from the formulation with the linear-map operator norm.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixLogMGFCoordinateNorm

theorem contract : matrixLogMGFStatement.{u} := coordinate_of_operator_norm MatrixLogMGFOperatorNorm.contract

end NumStability.HDP.Contract.MatrixLogMGFCoordinateNorm
