import ComputationalMathematics.Source.MeasureConcentration.DiscreteSpaces.NormalizedHammingCubeConcentration.Signature
import ComputationalMathematics.HDP.Metric.Hamming.Concentration

/-!
# Proof of the centered ψ₂ bound on the normalized Hamming cube

The statement is the general ψ₂ bound `exists_psiTwoNorm_bound` for functions of a
uniform point of the Hamming cube. It holds in every positive dimension, for every
real function and every measurable random point with the uniform law, with the
expectation and the optimal Lipschitz constant for the normalized Hamming distance.
-/

noncomputable section

namespace NumStability.HDP.Contract

theorem normalized_hamming_cube_concentration : normalizedHammingCubeConcentrationStatement :=
  NumStability.HDP.Metric.Hamming.exists_psiTwoNorm_bound

end NumStability.HDP.Contract
