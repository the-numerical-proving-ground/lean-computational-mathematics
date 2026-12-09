import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropicPairInnerProductMoment.Signature

/-! contract for the second assertion of. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- second assertion, two independent
isotropic random vectors in `ℝⁿ` have expected squared inner product `n`. -/
theorem isotropic_pair_inner_product_moment :
    isotropic_pair_inner_product_moment_contract_type := by
  intro n Ω _ μ _ X Y hXLp hYLp hXiso hYiso hIndep
  exact NumStability.HDP.Vector.Isotropy.integral_inner_sq_eq_card
    hXLp hYLp hXiso hYiso hIndep

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen second assertion of. -/
theorem isotropic_pair_inner_product_moment_contract :
    isotropic_pair_inner_product_moment_contract_type :=
  isotropic_pair_inner_product_moment


end NumStability.HDP.Contract
