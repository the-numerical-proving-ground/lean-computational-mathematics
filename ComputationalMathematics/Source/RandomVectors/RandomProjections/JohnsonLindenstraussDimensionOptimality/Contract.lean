import ComputationalMathematics.Source.RandomVectors.RandomProjections.JohnsonLindenstraussDimensionOptimality.Signature
import ComputationalMathematics.HDP.Metric.RoundedJohnsonLindenstraussLowerBound

/-!
# Proof of the optimality of the Johnson–Lindenstrauss dimension

The statement is the lower bound for near-isometric embeddings of a suitable `N`-point set, in
the squared and the unsquared form, proved in
`NumStability.HDP.Metric.RoundedJohnsonLindenstraussLowerBound`.
-/
noncomputable section
namespace NumStability.HDP.Contract.JohnsonLindenstraussDimensionOptimality

theorem contract : Statement :=
  NumStability.HDP.Metric.RoundedJohnsonLindenstraussLowerBound.exists_full_range_squared_and_ordinary_lower_bounds

end NumStability.HDP.Contract.JohnsonLindenstraussDimensionOptimality
