import ComputationalMathematics.Source.MeasureConcentration.ProductAndConvexMeasures.PotentialHessian.Signature
import ComputationalMathematics.HDP.Metric.Hessian

/-!
# The Hessian matrix and second partial derivatives: proof

Differentiability near `x` and differentiability of the derivative at `x` give the first and
iterated directional derivatives (`NumStability.HDP.Metric.Hessian.first_directional_hasDerivAt`,
`NumStability.HDP.Metric.Hessian.second_directional_hasDerivAt`) and the symmetry of the
second derivative (`NumStability.HDP.Metric.Hessian.secondDerivativeMatrix_isSymm`), in every
dimension.
-/
noncomputable section
namespace NumStability.HDP.Contract.PotentialHessian

theorem contract : potentialHessianStatement := by
  intro n U x hNear hSecond
  have hx : DifferentiableAt ℝ U x := hNear.self_of_nhds
  have hSym : Matrix.IsSymm (hessian U x) :=
    NumStability.HDP.Metric.Hessian.secondDerivativeMatrix_isSymm U x coordinateVector hNear hSecond
  refine ⟨?_, ?_, hSym⟩
  · intro i
    exact NumStability.HDP.Metric.Hessian.first_directional_hasDerivAt U (coordinateVector i) x hx
  · intro i j
    have hForward : HasDerivAt
        (fun t : ℝ => coordinatePartial U j (coordinateLine x i t)) (hessian U x i j) 0 :=
      NumStability.HDP.Metric.Hessian.second_directional_hasDerivAt U
        (coordinateVector i) (coordinateVector j) x hNear hSecond
    have hReverse : HasDerivAt
        (fun t : ℝ => coordinatePartial U i (coordinateLine x j t)) (hessian U x j i) 0 :=
      NumStability.HDP.Metric.Hessian.second_directional_hasDerivAt U
        (coordinateVector j) (coordinateVector i) x hNear hSecond
    have hSwap : hessian U x j i = hessian U x i j := by
      change (hessian U x).transpose = hessian U x at hSym
      exact congrFun (congrFun hSym i) j
    rw [hSwap] at hReverse
    exact ⟨hForward, hReverse, hForward.deriv.symm, hReverse.deriv.symm⟩

end NumStability.HDP.Contract.PotentialHessian
