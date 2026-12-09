/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.MaterialVelocityTarget

/-!
# Time derivative of displacement
-/

namespace NumStability.ConservationLaws

/-- Time differentiation of the displacement vector gives its velocity components. -/
theorem materialVelocityFormula : materialVelocityTarget := by
  intro X Y x y t hX hY
  have hfirst : HasDerivAt (fun τ => X x y τ - x)
      (deriv (fun τ => X x y τ) t) t := by
    simpa using (hX.hasDerivAt.sub_const x)
  have hsecond : HasDerivAt (fun τ => Y x y τ - y)
      (deriv (fun τ => Y x y τ) t) t := by
    simpa using (hY.hasDerivAt.sub_const y)
  simpa [materialVelocity, materialDisplacement, currentMaterialLocation,
    deriv_sub_const] using hfirst.prodMk hsecond

end NumStability.ConservationLaws
