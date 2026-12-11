import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLaplaceTransformCoordinateNorm.Equivalence
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLaplaceTransformOperatorNorm.Contract

/-!
# Proof of the Laplace transform bound with the coordinate operator norm

The bound follows from the formulation with the linear-map operator norm.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixLaplaceTransformCoordinateNorm

/-- The Laplace transform bound with the coordinate operator norm, for every `n ≥ 1`, every
finite family and every `t, θ ≥ 0`. -/
theorem contract : Statement.{u} :=
  coordinate_laplace_of_operator_norm MatrixLaplaceTransformOperatorNorm.contract

end NumStability.HDP.Contract.MatrixLaplaceTransformCoordinateNorm
