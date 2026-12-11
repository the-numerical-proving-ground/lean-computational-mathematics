import ComputationalMathematics.HDP.Metric.Permutation.LipschitzConcentration
import ComputationalMathematics.Source.MeasureConcentration.DiscreteSpaces.SymmetricGroupConcentration.Signature

/-!
# Proof of concentration on the symmetric group

The general concentration bound for functions of a uniform random permutation,
stated with the infimum of the nonnegative Lipschitz constants, which is attained.
It holds for every real function and every measurable random permutation with the
uniform law, including the one-element group.
-/

namespace NumStability.HDP.Contract

/-- Concentration of functions on the symmetric group with the normalized Hamming
distance. -/
theorem symmetric_group_concentration :
    symmetricGroupConcentrationStatement := by
  exact NumStability.HDP.Metric.Permutation.exists_universal_sInf_bound

end NumStability.HDP.Contract
