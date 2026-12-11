import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterCoordinateOperatorNorm.Equivalence
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterBochnerExpectation.Contract

/-!
# Proof of the Ahlswede–Winter bound with the coordinate operator norm

The bound follows from the formulation with the linear-map operator norm.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.AhlswedeWinterCoordinateOperatorNorm

theorem contract : Statement.{u} := coordinate_of_operator_norm AhlswedeWinterBochnerExpectation.contract

end NumStability.HDP.Contract.AhlswedeWinterCoordinateOperatorNorm
