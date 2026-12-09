/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAdvectionGlobal
import ComputationalMathematics.Source.ConservationLaws.Advection.AdvectedProfileEvolution

/-!
# Global scope



the source's arbitrary-profile propagation statement separate from the
regularity required by its classical PDE reading.
-/

namespace NumStability

/-- with its two regularity scopes made explicit: every scalar
profile is transported unchanged, and a globally differentiable profile is a
classical solution of the scalar advection equation at every point. -/
theorem advectedProfile
    (profile : ℝ → ℝ) (speed : ℝ) :
    (∀ x t, travelingWave profile speed (x + speed * t) t = profile x) ∧
      (Differentiable ℝ profile →
        IsLinearAdvectionSolution (travelingWave profile speed) speed) := by
  constructor
  · exact profilePropagates profile speed
  · exact travelingWave_isLinearAdvectionSolution speed

end NumStability
