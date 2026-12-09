import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.SignBilinearNormBound.Signature

/-! Display: the bilinear sign bound extends by homogeneity and the
coordinate-cube extreme-point argument to arbitrary real vectors. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

theorem sign_bilinear_norm_bound : sign_bilinear_norm_bound_contract_type := by
  intro m n A hsign x y
  exact bilinearValue_le_norm_mul_norm_of_sign A hsign x y

set_option linter.style.nameCheck false in
theorem sign_bilinear_norm_bound_contract : sign_bilinear_norm_bound_contract_type :=
  sign_bilinear_norm_bound


end NumStability.HDP.Contract
