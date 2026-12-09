import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.SymmetricGrothendieckRelaxation.Signature

/-! the symmetric positive-semidefinite or zero-diagonal
quadratic form satisfies the factor-two Grothendieck bound. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

universe u

theorem symmetric_grothendieck_relaxation : symmetric_grothendieck_relaxation_contract_type.{u} := by
  intro K hGroth n A hA hcase hquad
  exact symmetricQuadratic_grothendieck_bound K hGroth A hA hcase hquad

set_option linter.style.nameCheck false in
theorem symmetric_grothendieck_relaxation_contract :
    symmetric_grothendieck_relaxation_contract_type.{u} :=
  symmetric_grothendieck_relaxation


end NumStability.HDP.Contract
