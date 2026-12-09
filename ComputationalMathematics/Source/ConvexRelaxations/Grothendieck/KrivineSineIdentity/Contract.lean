import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.KrivineSineIdentity.Signature

/-! Display: the sine-kernel form of the desired arcsine identity. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem krivine_sine_identity : krivine_sine_identity_contract_type := by
  intro n u v _ _
  rw [NumStability.HDP.Tensor.krivineFeature_inner,
    NumStability.HDP.Tensor.krivineBeta_mul_pi_div_two]

set_option linter.style.nameCheck false in
theorem krivine_sine_identity_contract : krivine_sine_identity_contract_type :=
  krivine_sine_identity


end NumStability.HDP.Contract
