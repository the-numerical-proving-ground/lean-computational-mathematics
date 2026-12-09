import ComputationalMathematics.Source.ConvexRelaxations.SemidefiniteProgramming.SemidefiniteConvexity.Signature

/-! Every finite semidefinite program has a convex feasible set and a linear objective. -/

namespace NumStability.HDP.Contract

theorem sdp_convex :
    sdp_convex__contract_type := by
  intro n m P
  refine ⟨P.feasibleSet_convex, ?_, ?_⟩
  · intro X Y
    exact NumStability.HDP.Optimization.matrixInner_add P.objective X Y
  · intro a X
    exact NumStability.HDP.Optimization.matrixInner_smul a P.objective X

set_option linter.style.nameCheck false in
theorem sdp_convex__contract :
    sdp_convex__contract_type :=
  sdp_convex


end NumStability.HDP.Contract
