import ComputationalMathematics.Source.RandomVectors.Geometry.CenteredIndependentInnerProduct.Signature

/-! contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

/-- independent centered isotropic vectors
have expected squared distance `2n`. -/
theorem centered_independent_inner_product : centered_independent_inner_product_contract_type := by
  intro n Ω _ μ _ X Y hXLp hYLp hXmean hYmean hXiso hYiso hIndep
  exact NumStability.HDP.Vector.Isotropy.integral_vecNorm2Sq_sub_eq_two_mul_card
    hXLp hYLp hXmean hYmean hXiso hYiso hIndep

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem centered_independent_inner_product_contract : centered_independent_inner_product_contract_type :=
  centered_independent_inner_product


end NumStability.HDP.Contract
