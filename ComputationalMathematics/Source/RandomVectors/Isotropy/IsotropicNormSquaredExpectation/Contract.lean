import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropicNormSquaredExpectation.Signature

/-! contract for the first assertion of. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- first assertion, the expected squared
Euclidean norm of an isotropic random vector in `ℝⁿ` equals `n`. -/
theorem isotropic_norm_squared_expectation :
    isotropic_norm_squared_expectation_contract_type := by
  intro n Ω _ μ _ X hLp hX
  exact NumStability.HDP.Vector.Isotropy.integral_vecNorm2Sq_eq_card hLp hX

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen first assertion of. -/
theorem isotropic_norm_squared_expectation_contract :
    isotropic_norm_squared_expectation_contract_type :=
  isotropic_norm_squared_expectation


end NumStability.HDP.Contract
