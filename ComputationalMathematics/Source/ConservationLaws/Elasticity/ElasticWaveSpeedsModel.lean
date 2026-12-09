/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Analysis.Real.Sqrt

/-!
# Plane elastic wave speeds

The compressional and shear speeds use the material formulas displayed in
 Their positivity regimes are handled by
the claims that use them.
-/

namespace NumStability.ConservationLaws

/-- Compressional-wave speed for Lamé parameters and density. -/
noncomputable def compressionalWaveSpeed
    (lameLambda shearModulus density : ℝ) : ℝ :=
  Real.sqrt ((lameLambda + 2 * shearModulus) / density)

/-- Shear-wave speed for shear modulus and density. -/
noncomputable def shearWaveSpeed
    (shearModulus density : ℝ) : ℝ :=
  Real.sqrt (shearModulus / density)

end NumStability.ConservationLaws
