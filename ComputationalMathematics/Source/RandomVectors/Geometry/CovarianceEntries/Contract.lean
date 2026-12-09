import ComputationalMathematics.HDP.Vector.Covariance
import ComputationalMathematics.Source.RandomVectors.Geometry.CovarianceEntries.Signature

/-! contract for the covariance-entry formula in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- covariance-matrix entries are the
covariances of pairs of coordinates. -/
theorem covariance_entries :
    covariance_entries__contract_type := by
  intro n Ω _ μ _ X _ i j
  exact congrFun
    (congrFun
      (NumStability.HDP.Vector.Covariance.covarianceMatrix_eq_centeredOuter μ X) i) j

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen covariance-entry signature. -/
theorem covariance_entries__contract :
    covariance_entries__contract_type :=
  covariance_entries


end NumStability.HDP.Contract
