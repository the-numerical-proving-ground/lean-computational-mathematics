/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import ComputationalMathematics.Source.ConservationLaws.Elasticity.MaxwellConstraintPropagationModel
import Mathlib.Tactic

/-!
# Divergence of a Cartesian curl under commuting mixed partials
-/

namespace NumStability.ConservationLaws

/-- A scalar multiple of curl has zero divergence when the three relevant
pairs of mixed spatial partials agree. -/
theorem maxwellScaledCurl_divergence_zero
    (scale : ℝ) (field : MaxwellField) (position : MaxwellVector) (time : ℝ)
    (hmixed : HasMaxwellMixedSpatialPartialsAt field position time) :
    maxwellDivergence (maxwellScaledCurlField scale field) position time = 0 := by
  rcases hmixed with ⟨a, b, c, h21, h20, h12, h10, h02, h01⟩
  have h0 : maxwellSpatialPartial (maxwellScaledCurlField scale field)
      0 0 position time = scale * (a - b) := by
    change deriv (fun s => scale *
      (maxwellSpatialPartial field 2 1 (Function.update position 0 s) time -
        maxwellSpatialPartial field 1 2 (Function.update position 0 s) time))
      (position 0) = scale * (a - b)
    exact (HasDerivAt.const_mul scale (HasDerivAt.sub h21 h12)).deriv
  have h1 : maxwellSpatialPartial (maxwellScaledCurlField scale field)
      1 1 position time = scale * (c - a) := by
    change deriv (fun s => scale *
      (maxwellSpatialPartial field 0 2 (Function.update position 1 s) time -
        maxwellSpatialPartial field 2 0 (Function.update position 1 s) time))
      (position 1) = scale * (c - a)
    exact (HasDerivAt.const_mul scale (HasDerivAt.sub h02 h20)).deriv
  have h2 : maxwellSpatialPartial (maxwellScaledCurlField scale field)
      2 2 position time = scale * (b - c) := by
    change deriv (fun s => scale *
      (maxwellSpatialPartial field 1 0 (Function.update position 2 s) time -
        maxwellSpatialPartial field 0 1 (Function.update position 2 s) time))
      (position 2) = scale * (b - c)
    exact (HasDerivAt.const_mul scale (HasDerivAt.sub h10 h01)).deriv
  unfold maxwellDivergence
  rw [h0, h1, h2]
  ring

end NumStability.ConservationLaws
