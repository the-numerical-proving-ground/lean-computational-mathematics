import ComputationalMathematics.Source.ConvexRelaxations.Grothendieck.GrothendieckBound288.Signature

/-! The elementary Gaussian proof gives a universal Grothendieck constant at most 288. -/

namespace NumStability.HDP.Contract

universe u

theorem grothendieck_bound_288 :
    grothendieck_bound_288__contract_type.{u} :=
  NumStability.HDP.Optimization.isGrothendieckConstant_288

set_option linter.style.nameCheck false in
theorem grothendieck_bound_288__contract :
    grothendieck_bound_288__contract_type.{u} :=
  grothendieck_bound_288


end NumStability.HDP.Contract
