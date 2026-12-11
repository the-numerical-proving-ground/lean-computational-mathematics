import ComputationalMathematics.HDP.Metric.Hamming.Concentration
import ComputationalMathematics.Source.MeasureConcentration.DiscreteSpaces.HammingCubeConcentration.Signature

/-!
# Proof of concentration on the normalized Hamming cube

The statement is the general ψ₂ bound `exists_psiTwoNorm_bound` for functions of a
uniform point of the Hamming cube, valid for every real function and every
measurable random point with the uniform law.
-/

namespace NumStability.HDP.Contract

/-- Concentration on the normalized Hamming cube, from the general ψ₂ bound for
functions of a uniform point of the cube. -/
theorem hamming_cube_concentration : hammingCubeConcentrationStatement :=
  NumStability.HDP.Metric.Hamming.exists_psiTwoNorm_bound

end NumStability.HDP.Contract
