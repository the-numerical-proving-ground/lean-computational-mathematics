/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAdvection

/-!
# Advected Profile Evolution



differentiable reading of the translated-profile solution claim.
-/

namespace NumStability

/-- an arbitrary profile is transported unchanged along the
characteristic `x + speed * t`, with no regularity assumption. -/
theorem profilePropagates
    {E : Type*} (profile : ℝ → E) (speed x t : ℝ) :
    travelingWave profile speed (x + speed * t) t = profile x :=
  travelingWave_at_translated_point profile speed x t

/-- a differentiable scalar profile translated at
constant speed is a classical solution of the scalar advection equation. -/
theorem scalarAdvection
    {profile : ℝ → ℝ} {profile' speed x t : ℝ}
    (hprofile : HasDerivAt profile profile' (x - speed * t)) :
    IsLinearAdvectionSolutionAt
      (travelingWave profile speed) speed x t :=
  travelingWave_isLinearAdvectionSolutionAt speed x t hprofile

end NumStability
