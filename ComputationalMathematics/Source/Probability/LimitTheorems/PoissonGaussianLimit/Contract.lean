import ComputationalMathematics.Source.Probability.LimitTheorems.PoissonGaussianLimit.Signature

/-!
# Poisson normal approximation

The standardized real Poisson laws converge weakly to the standard normal law
as the rate tends to infinity.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.LimitTheorems
open NumStability.HDP.Scalar.PoissonNormal

/-- The standardized Poisson law converges weakly to the standard normal law. -/
theorem poisson_gaussian_limit :
    Tendsto standardizedPoissonLaw atTop
      (𝓝 (⟨standardNormalLaw, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_standardizedPoissonLaw

/-- The implementation inhabits the frozen source-facing signature. -/
theorem poisson_gaussian_limit_contract :
    poisson_gaussian_limit_contract_type :=
  poisson_gaussian_limit

end NumStability.HDP.Contract
