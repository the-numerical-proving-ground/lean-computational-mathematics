import ComputationalMathematics.HDP.Optimization.GrothendieckConstant

/-! Frozen proof-free signature for the first proof of. -/

namespace NumStability.HDP.Contract

universe u

set_option linter.style.nameCheck false in
def grothendieck_bound_288__contract_type : Prop :=
  NumStability.HDP.Optimization.IsGrothendieckConstant.{u} 288


end NumStability.HDP.Contract
