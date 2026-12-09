import ComputationalMathematics.HDP.Vector.Covariance
import ComputationalMathematics.Source.RandomVectors.Geometry.CovarianceDefinition.Signature

/-! contract for the covariance-matrix definition in. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

/-- covariance is the expected centered outer
product, equivalently the second-moment matrix minus the outer product of means. -/
theorem covariance_def :
    covariance_def__contract_type := by
  intro n Ω _ μ _ X hX
  constructor
  · exact NumStability.HDP.Vector.Covariance.covarianceMatrix_eq_centeredOuter μ X
  · exact
      NumStability.HDP.Vector.Covariance.covarianceMatrix_eq_secondMoment_sub_outer X hX

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen covariance-definition signature. -/
theorem covariance_def__contract :
    covariance_def__contract_type :=
  covariance_def


end NumStability.HDP.Contract
