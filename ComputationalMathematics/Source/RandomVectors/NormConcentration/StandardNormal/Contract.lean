import ComputationalMathematics.Source.RandomVectors.NormConcentration.StandardNormal.Signature

/-! contract for the standard multivariate normal definition in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a standard normal vector has independent
standard-normal coordinates, equivalently the product standard-Gaussian law. -/
theorem standard_normal_def :
    standard_normal_def__contract_type := by
  intro n Ω _ μ _ X
  exact ⟨Iff.rfl,
    NumStability.HDP.Vector.Gaussian.isStandardNormal_iff_iIndepFun_hasLaw⟩

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen definition signature. -/
theorem standard_normal_def__contract :
    standard_normal_def__contract_type :=
  standard_normal_def


end NumStability.HDP.Contract
