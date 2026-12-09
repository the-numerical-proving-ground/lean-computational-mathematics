import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.SemidefiniteFeasibility.Signature

/-! Frozen proof-free signature for display. -/

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def semidefinite_program_representation_contract_type : Prop :=
  semidefinite_feasibility_contract_type


end NumStability.HDP.Contract
