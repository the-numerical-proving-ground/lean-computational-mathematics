/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.PressureExpansionTarget
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pressure first variation
-/

namespace NumStability.ConservationLaws

/-- The derivative form of the pressure expansion preceding. -/
theorem pressureExpansion : pressureExpansionTarget := by
  intro pressureLaw densityBackground pressureSlope densityPerturbation _hdensity hpressure
  have hline : HasDerivAt
      (fun amplitude : ℝ => densityBackground + amplitude * densityPerturbation)
      densityPerturbation 0 := by
    exact HasDerivAt.const_add _ (hasDerivAt_mul_const _)
  have hpressureAt : HasDerivAt pressureLaw pressureSlope
      (densityBackground + (0 : ℝ) * densityPerturbation) := by
    simpa using hpressure
  exact HasDerivAt.comp 0 hpressureAt hline

end NumStability.ConservationLaws
