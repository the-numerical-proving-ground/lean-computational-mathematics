import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.SemidefiniteFeasibility.Signature

/-! finite semidefinite programs with equality constraints. -/

namespace NumStability.HDP.Contract

theorem semidefinite_feasibility : semidefinite_feasibility_contract_type := by
  intro n m A B b
  refine ⟨⟨A, B, b⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro X
    rfl
  · intro X
    rfl
  · intro X
    rfl

set_option linter.style.nameCheck false in
theorem semidefinite_feasibility_contract : semidefinite_feasibility_contract_type :=
  semidefinite_feasibility


end NumStability.HDP.Contract
