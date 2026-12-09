/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.Transport.UniformAdvection
import ComputationalMathematics.Source.ConservationLaws.Advection.ScalarAdvection
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ScalarHyperbolicity

/-!
# Uniform transport model


1, the scalar specialization and constant-velocity contaminant
transport discussion, .,
distinguishes classical and integral solutions.

The kinematic premise says each material trajectory carries the same field
value. It implies actual solution satisfaction, with differentiability or
interval integrability stated explicitly. Scalar hyperbolicity and the earlier
scalar/system equation correspondence are retained. No empirical model error
or additional physical constitutive law is asserted.
-/

open MeasureTheory

namespace NumStability

/-- Real-scalar hyperbolicity, scalar specialization, and actual solution
satisfaction for fields carried unchanged by a constant-velocity flow. -/
theorem uniformTransportModel (speed : ℝ) :
    IsRealHyperbolicMatrix (constantCoefficientScalarMatrix speed) ∧
    (∀ q x t, constantLinearSystemAt
        (scalarAsOneComponentSystem q) (constantCoefficientScalarMatrix speed) x t ↔
      scalarAdvectionAt q speed x t) ∧
    ∀ q : ℝ → ℝ → ℝ, IsUniformAdvection q speed →
      (Differentiable ℝ (fun x => q x 0) → IsLinearAdvectionSolution q speed) ∧
      ((∀ a b, IntervalIntegrable (fun x => q x 0) volume a b) →
        IsRectangleConservationLawSolution q (fun state => speed * state)) := by
  refine ⟨scalarEquation_isHyperbolic speed,
    fun q x t => isOneDimensionalSpecialization q speed x t, ?_⟩
  intro q h
  exact ⟨h.isLinearAdvectionSolution, h.isRectangleConservationLawSolution⟩

end NumStability
