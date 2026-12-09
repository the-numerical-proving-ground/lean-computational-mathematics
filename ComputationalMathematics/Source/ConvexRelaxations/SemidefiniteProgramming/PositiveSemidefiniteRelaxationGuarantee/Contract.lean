import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.PositiveSemidefiniteRelaxationGuarantee.Signature

/-! the sign optimum of a symmetric positive-semidefinite
quadratic form is within factor `2 * K` of its unit-vector relaxation. -/

namespace NumStability.HDP.Contract

open NumStability.HDP.Optimization

theorem positive_semidefinite_relaxation_guarantee : positive_semidefinite_relaxation_guarantee_contract_type := by
  intro K hGroth n _ A _hSymm hA
  exact grothendieck_relaxation_guarantee K hGroth A hA

set_option linter.style.nameCheck false in
theorem positive_semidefinite_relaxation_guarantee_contract : positive_semidefinite_relaxation_guarantee_contract_type :=
  positive_semidefinite_relaxation_guarantee


end NumStability.HDP.Contract
