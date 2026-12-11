import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.StronglyConvexPotentialConcentration.Signature
import ComputationalMathematics.HDP.Vector.StronglyConvexConcentration

/-!
# Concentration for measures with strongly convex potentials: proof

This is `NumStability.HDP.Vector.StronglyConvexConcentration.hessian_realization_optimal_bound`,
with constant `4096 √2 e`, applied under the local differentiability hypotheses on `U`, in
every dimension and at the optimal Lipschitz constant.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace NumStability.HDP.Contract.StronglyConvexPotentialConcentration

theorem contract : stronglyConvexPotentialConcentrationStatement.{u} := by
  refine ⟨(4096 * Real.exp 1) * Real.sqrt 2, by positivity, ?_⟩
  intro n Ω _ P _ X U κ hX hLaw hReg hκ hM f hne
  exact NumStability.HDP.Vector.StronglyConvexConcentration.hessian_realization_optimal_bound
    n U κ hκ (fun x => (hReg x).1) (fun x => (hReg x).2) hM Ω P X hX hLaw f hne

end NumStability.HDP.Contract.StronglyConvexPotentialConcentration
