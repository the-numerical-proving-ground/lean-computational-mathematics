import ComputationalMathematics.Source.RandomVectors.Geometry.CenteredCovariance.Signature

/-! contract for the centered covariance identity in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- for a zero-mean random vector, covariance and
second-moment matrices coincide. -/
theorem centered_covariance :
    centered_covariance__contract_type := by
  intro n Ω _ μ _ X hX hMean
  exact
    NumStability.HDP.Vector.Covariance.covarianceMatrix_eq_secondMomentMatrix X hX hMean

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen centered-covariance signature. -/
theorem centered_covariance__contract :
    centered_covariance__contract_type :=
  centered_covariance


end NumStability.HDP.Contract
