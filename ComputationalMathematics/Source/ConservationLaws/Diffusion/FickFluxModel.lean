/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Basic.Real.Basic

/-!
# Fick constitutive flux in one dimension

The gradient state is the spatial derivative of linear tracer density, rather
than the density itself. Flux is signed rightward tracer mass per time. The
coefficient is the diffusion coefficient; positive values give flux down the
gradient. This constitutive definition does not impose conservation or derive
the microscopic law. It records the flux model introduced in the relation.
-/

namespace NumStability.ConservationLaws

/-- Fick flux as a function of the spatial-gradient state and diffusion coefficient. -/
noncomputable def fickFlux (coefficient gradient : ℝ) : ℝ :=
  -(coefficient * gradient)

end NumStability.ConservationLaws
