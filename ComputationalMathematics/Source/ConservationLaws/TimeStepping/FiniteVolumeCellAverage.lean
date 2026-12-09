/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.CellAverage

/-!
# Finite-volume cell averages



the state over a grid cell divided by the cell volume, rather than a pointwise
state value.
-/

namespace NumStability

/-- the one-dimensional finite-volume cell average for an `m`-component
state. -/
noncomputable abbrev finiteVolumeCellAverage {m : ℕ}
    (state : ℝ → (Fin m → ℝ)) (left right : ℝ) : Fin m → ℝ :=
  oneDimensionalCellAverage state left right

/-- The cell-average definition, with the nondegenerate-cell and
Bochner-integrability assumptions made explicit. -/
theorem finiteVolumeCellAverage_spec {m : ℕ}
    (state : ℝ → (Fin m → ℝ)) {left right : ℝ}
    (hcell : left < right)
    (hstate : IntervalIntegrable state MeasureTheory.volume left right) :
    IsOneDimensionalCellAverage state left right
      (finiteVolumeCellAverage state left right) :=
  oneDimensionalCellAverage_isCellAverage state hcell hstate

end NumStability
