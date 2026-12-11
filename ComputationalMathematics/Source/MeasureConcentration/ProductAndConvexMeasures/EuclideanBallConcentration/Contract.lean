import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.EuclideanBallConcentration.Signature
import ComputationalMathematics.HDP.Vector.UniformBallConcentration

/-!
# Concentration on the Euclidean ball of radius `√n`: proof

The statement is
`NumStability.HDP.Vector.UniformBallConcentration.exists_allfinite_ball_realization_concentration`,
obtained by transporting Gaussian concentration to the uniform law on the ball. It includes
the one-point ball in dimension zero and functions with Lipschitz constant zero.
-/

noncomputable section
universe u
namespace NumStability.HDP.Contract.EuclideanBallConcentration

/-- Lipschitz functions of a uniform random point of the ball of radius `√n` concentrate, with
one constant for all dimensions. -/
theorem euclidean_ball_concentration : Statement.{u} := by
  exact NumStability.HDP.Vector.UniformBallConcentration.exists_allfinite_ball_realization_concentration

end NumStability.HDP.Contract.EuclideanBallConcentration
