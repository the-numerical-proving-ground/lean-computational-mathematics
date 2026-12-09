/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.FickFluxTarget

/-!
# Fick flux formula

The source's constitutive flux formula is the defining value of the scalar
gradient-state model. Its physical interpretation is recorded in FickFluxModel.
-/

namespace NumStability.ConservationLaws

/-- The Fick flux model has the value displayed in. -/
theorem fickFluxFormula : fickFluxTarget := by
  intro coefficient gradient
  rfl

end NumStability.ConservationLaws
