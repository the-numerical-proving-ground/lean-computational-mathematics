import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.SymmetricGrothendieckBound.Signature

/-! Display: the symmetric quadratic version of Grothendieck's
inequality has absolute bound `2 * K`. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

universe u

theorem symmetric_grothendieck_bound : symmetric_grothendieck_bound_contract_type.{u} := by
  intro K hGroth n A hA hcase hquad
  exact symmetricQuadratic_grothendieck_bound K hGroth A hA hcase hquad

set_option linter.style.nameCheck false in
theorem symmetric_grothendieck_bound_contract : symmetric_grothendieck_bound_contract_type.{u} :=
  symmetric_grothendieck_bound


end NumStability.HDP.Contract
