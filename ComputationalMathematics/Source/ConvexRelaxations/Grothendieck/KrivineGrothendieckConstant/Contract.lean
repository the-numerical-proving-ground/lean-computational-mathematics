import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.KrivineGrothendieckConstant.Signature

/-! one absolute constant bounded by `1.783` controls every
finite real bilinear form satisfying the sign test. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

universe u

theorem krivine_grothendieck_constant : krivine_grothendieck_constant_contract_type.{u} := by
  refine ⟨NumStability.HDP.Tensor.krivineBeta⁻¹,
    NumStability.HDP.Tensor.inv_krivineBeta_lt_1783_div_1000.le, ?_⟩
  intro m n A hsign
  exact NumStability.HDP.Optimization.isGrothendieckConstant_inv_krivineBeta
    A hsign

set_option linter.style.nameCheck false in
theorem krivine_grothendieck_constant_contract : krivine_grothendieck_constant_contract_type.{u} :=
  krivine_grothendieck_constant


end NumStability.HDP.Contract
