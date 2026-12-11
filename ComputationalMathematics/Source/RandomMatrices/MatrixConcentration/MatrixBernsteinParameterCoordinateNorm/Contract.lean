import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterCoordinateNorm.Equivalence
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinParameterOperatorNorm.Contract

/-!
# Proof of the matrix Bernstein parameter optimization with the coordinate operator norm

The statement follows from the formulation with the linear-map operator norm.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixBernsteinParameterCoordinateNorm

/-- The matrix Bernstein parameter optimization with the coordinate operator norm, obtained
from the linear-map version through the pointwise equality of the two norms. -/
theorem contract : Statement.{u} :=
  coordinate_parameter_choice_of_operator_norm MatrixBernsteinParameterOperatorNorm.contract

end NumStability.HDP.Contract.MatrixBernsteinParameterCoordinateNorm
