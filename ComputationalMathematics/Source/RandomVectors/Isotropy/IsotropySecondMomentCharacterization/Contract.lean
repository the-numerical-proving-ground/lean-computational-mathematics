import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropySecondMomentCharacterization.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a random vector is isotropic exactly
when its second-moment matrix is the identity. -/
theorem isotropy_second_moment_characterization :
    isotropy_second_moment_characterization_contract_type := by
  intro n Ω _ μ _ X _
  rfl

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem isotropy_second_moment_characterization_contract :
    isotropy_second_moment_characterization_contract_type :=
  isotropy_second_moment_characterization


end NumStability.HDP.Contract
