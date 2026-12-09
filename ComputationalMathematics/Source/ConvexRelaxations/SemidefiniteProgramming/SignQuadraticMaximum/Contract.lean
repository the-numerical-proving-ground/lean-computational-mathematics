import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.SignQuadraticMaximum.Signature

/-! Display: quadratic optimization over finite sign vectors. -/

namespace NumStability.HDP.Contract

theorem sign_quadratic_maximum : sign_quadratic_maximum_contract_type := by
  intro n A _
  obtain ⟨x, hx⟩ := NumStability.HDP.Optimization.exists_signQuadraticValue_eq_maximum A
  exact ⟨x, hx, NumStability.HDP.Optimization.signQuadraticValue_le_maximum A⟩

set_option linter.style.nameCheck false in
theorem sign_quadratic_maximum_contract : sign_quadratic_maximum_contract_type :=
  sign_quadratic_maximum


end NumStability.HDP.Contract
