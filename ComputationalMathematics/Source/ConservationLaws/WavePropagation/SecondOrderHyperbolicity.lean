/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.SecondOrder.Classification
import Mathlib.Analysis.Real.Sqrt

/-!
# Second-order wave classification



Positive bulk modulus and density give a positive sound speed.
-/

namespace NumStability

/-- The positive-material sound speed in the relation gives the hyperbolic
second-order principal part asserted immediately after that equation. -/
theorem secondOrderHyperbolic
    (bulkModulus density : ℝ)
    (hbulkModulus : 0 < bulkModulus) (hdensity : 0 < density) :
    (wavePrincipalPart (Real.sqrt (bulkModulus / density))).IsHyperbolic :=
  wavePrincipalPart_isHyperbolic _ (Real.sqrt_pos.2 (div_pos hbulkModulus hdensity))


end NumStability
