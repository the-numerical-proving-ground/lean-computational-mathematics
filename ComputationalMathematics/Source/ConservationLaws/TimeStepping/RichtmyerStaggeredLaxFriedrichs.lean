/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.RichtmyerPredictor
import Mathlib.Tactic.Ring

/-!
# The Richtmyer predictor as a staggered LF step

The half-time interface predictor is exactly the Lax–Friedrichs update
on the grid with both time and cell spacing halved, using the two old
states on either side of the staggered interface.
-/

namespace NumStability

/-- The predictor is the Lax–Friedrichs update on the
staggered half grid, at the interface between cells `-1` and `1`. -/
theorem richtmyerPredictor_eq_staggeredLaxFriedrichs
    {m : ℕ} (timeStep cellWidth : ℝ)
    (htime : 0 < timeStep) (hwidth : 0 < cellWidth)
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (old : ℤ → (Fin m → ℝ)) :
    richtmyerPredictor timeStep cellWidth physicalFlux
        (old (-1)) (old 1) =
      finiteVolumeUpdate (timeStep / 2) (cellWidth / 2) old
        (localInterfaceFlux
          (laxFriedrichsFlux (timeStep / 2) (cellWidth / 2)
            physicalFlux) old) 0 := by
  have htime2 : 0 < timeStep / 2 := by positivity
  have hwidth2 : 0 < cellWidth / 2 := by positivity
  ext k
  rw [richtmyerPredictor_eq_midpoint_sub_flux_jump, laxFriedrichsFlux_update_eq_average_sub_flux_difference
    (timeStep / 2) (cellWidth / 2) physicalFlux old 0 k
    htime2 hwidth2]
  simp only [Int.zero_sub]
  ring_nf

end NumStability
