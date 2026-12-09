import ComputationalMathematics.HDP.Vector.Covariance
import ComputationalMathematics.Source.RandomVectors.Geometry.CovarianceExpansion.Signature

/-! contract for the covariance expansion in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- covariance is the second-moment matrix minus
the outer product of the mean vector with itself. -/
theorem covariance_expansion :
    covariance_expansion__contract_type := by
  intro n Ω _ μ _ X hX
  exact NumStability.HDP.Vector.Covariance.covarianceMatrix_eq_secondMoment_sub_outer X hX

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen covariance-expansion signature. -/
theorem covariance_expansion__contract :
    covariance_expansion__contract_type :=
  covariance_expansion


end NumStability.HDP.Contract
