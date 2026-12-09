import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.SignBilinearNormCharacterization.Signature

/-! the sign-cube and max-coordinate-norm formulations of
the bilinear hypothesis are equivalent. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

theorem sign_bilinear_norm_characterization : sign_bilinear_norm_characterization_contract_type := by
  intro m n A
  exact signBound_iff_normBound A

set_option linter.style.nameCheck false in
theorem sign_bilinear_norm_characterization_contract : sign_bilinear_norm_characterization_contract_type :=
  sign_bilinear_norm_characterization


end NumStability.HDP.Contract
