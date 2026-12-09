/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Elasticity.PlaneNormalStressTarget

/-!
# Linear normal-stress model
-/

namespace NumStability.ConservationLaws

/-- The declared linear elastic normal-stress model has the constitutive value.
This verifies the model definition; it does not derive a material law. -/
theorem planeNormalStressFormula : planeNormalStressTarget := by
  intro lameLambda shearModulus extensionStrain hmodulus x t
  rfl

end NumStability.ConservationLaws
