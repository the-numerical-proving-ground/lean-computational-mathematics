/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.TracerDensityTarget

/-!
# Linear tracer density in

The correspondence records the conversion from volumetric tracer density to
mass per unit pipe length, on nonnegative physical inputs. The source gives
this convention immediately before.
-/

namespace NumStability.ConservationLaws

/-- Multiplication by cross-sectional area gives linear tracer density. -/
theorem densityDefinition : densityDefinitionTarget := by
  intro volumetricDensity area x t hdensity harea
  rfl

end NumStability.ConservationLaws
