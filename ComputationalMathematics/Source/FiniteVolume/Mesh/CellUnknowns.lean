/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.FiniteVolume.Mesh.CellUnknownsTarget

/-!
# Cell Unknowns

's cell data are indexed by a natural time level and a cell.

This module contains an accepted proof wrapper.
-/

set_option autoImplicit false

namespace NumStability.FiniteVolume.DiscreteModels

/-- 's cell data are indexed by a natural time level and a cell. -/
theorem cellUnknowns : cellUnknownsTarget := by
  intro Cell State
  rfl

end NumStability.FiniteVolume.DiscreteModels
