/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Basic.Real.Basic

/-!
# One-dimensional finite-volume cells

The cell on is the open interval between its two interfaces.
The integer `j` denotes the interface at `x_(j+1/2)`, so cell `i` has
interfaces `i - 1` and `i`.
-/

namespace NumStability

/-- the cell `C_i = (x_(i-1/2), x_(i+1/2))`. -/
abbrev finiteVolumeCell (interface : ℤ → ℝ) (i : ℤ) : Set ℝ :=
  Set.Ioo (interface (i - 1)) (interface i)

/-- The width of the cell, without assuming a uniform grid. -/
def finiteVolumeCellWidth (interface : ℤ → ℝ) (i : ℤ) : ℝ :=
  interface i - interface (i - 1)

/-- On an ordered cell, the source's cell and width notation resolve to an
open interval and its positive endpoint difference. -/
theorem cell_geometry (interface : ℤ → ℝ) (i : ℤ)
    (hcell : interface (i - 1) < interface i) :
    finiteVolumeCell interface i = Set.Ioo (interface (i - 1)) (interface i) ∧
      finiteVolumeCellWidth interface i = interface i - interface (i - 1) ∧
        0 < finiteVolumeCellWidth interface i := by
  exact ⟨rfl, rfl, sub_pos.mpr hcell⟩

end NumStability
