/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Elasticity.PlaneShearStressTarget

/-!
# Linear shear-stress model
-/

namespace NumStability.ConservationLaws

/-- The declared linear elastic shear-stress model has its constitutive value.
This verifies the model definition; it does not derive a material law. -/
theorem planeShearStressFormula : planeShearStressTarget := by
  intro shearModulus shearStrain hmodulus x t
  rfl

end NumStability.ConservationLaws
