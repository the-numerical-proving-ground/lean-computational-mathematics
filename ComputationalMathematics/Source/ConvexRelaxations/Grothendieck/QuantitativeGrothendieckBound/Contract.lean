import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.QuantitativeGrothendieckBound.Signature

/-! Display: under the inherited sign test, the same absolute
Grothendieck constant gives the homogeneous conclusion, which is equivalent
to the unit-vector conclusion. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

universe u

theorem quantitative_grothendieck_bound : quantitative_grothendieck_bound_contract_type.{u} := by
  let K := NumStability.HDP.Tensor.krivineBeta⁻¹
  have hGroth : IsGrothendieckConstant.{u} K :=
    NumStability.HDP.Optimization.isGrothendieckConstant_inv_krivineBeta
  have hK : 0 ≤ K := hGroth.nonneg
  refine ⟨K, NumStability.HDP.Tensor.inv_krivineBeta_lt_1783_div_1000.le, ?_⟩
  intro m n A hsign
  have hunit : UniversalUnitBound.{u} A K := hGroth A hsign
  have hequiv := universalUnitBound_iff_universalPiNormBound A K hK
  exact ⟨hequiv.mp hunit, hequiv⟩

set_option linter.style.nameCheck false in
theorem quantitative_grothendieck_bound_contract : quantitative_grothendieck_bound_contract_type.{u} :=
  quantitative_grothendieck_bound


end NumStability.HDP.Contract
