import ComputationalMathematics.Source.RandomVectors.Isotropy.NormalIsotropic.Signature

/-! contract for standard-normal isotropy in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the standard normal distribution is isotropic. -/
theorem normal_isotropic :
    normal_isotropic__contract_type := by
  intro n Ω _ μ _ X hX
  exact NumStability.HDP.Vector.Gaussian.isIsotropic_of_isStandardNormal hX

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen isotropy signature. -/
theorem normal_isotropic__contract :
    normal_isotropic__contract_type :=
  normal_isotropic


end NumStability.HDP.Contract
