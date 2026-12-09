import ComputationalMathematics.Source.RandomVectors.Isotropy.MarginalIsotropy.Signature

/-! contract for the marginal-variance characterization in. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

/-- a centered random vector is isotropic if
and only if its one-dimensional marginals have the Euclidean variance profile. -/
theorem marginal_isotropy :
    marginal_isotropy__contract_type := by
  intro n Ω _ μ _ X hLp hMean
  exact NumStability.HDP.Vector.Isotropy.isIsotropic_iff_marginalVariance X hLp hMean

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen marginal signature. -/
theorem marginal_isotropy__contract :
    marginal_isotropy__contract_type :=
  marginal_isotropy


end NumStability.HDP.Contract
