import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.SemidefiniteProgramRepresentation.Signature
import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.SemidefiniteFeasibility.Contract

/-! Display: the finite semidefinite-program schema. -/

namespace NumStability.HDP.Contract

theorem semidefinite_program_representation : semidefinite_program_representation_contract_type :=
  semidefinite_feasibility

set_option linter.style.nameCheck false in
theorem semidefinite_program_representation_contract : semidefinite_program_representation_contract_type :=
  semidefinite_program_representation


end NumStability.HDP.Contract
