/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.CenteredAndLaxFriedrichsFlux
import Mathlib.Tactic.Ring

/-!
# Richtmyer predictor

The two-state half-time predictor uses the same neighbor average and centered
physical-flux difference as a staggered Lax–Friedrichs step. The interface
numerical flux is the physical flux of that predicted state.
-/

namespace NumStability

/-- Half-time state between neighboring cells, using their old-level states. -/
noncomputable def richtmyerPredictor {m : ℕ}
    (timeStep cellWidth : ℝ)
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (left right : Fin m → ℝ) : Fin m → ℝ :=
  (1 / 2 : ℝ) • (left + right) -
    (timeStep / (2 * cellWidth)) • (physicalFlux right - physicalFlux left)

/-- componentwise: a neighbor-state average minus a
centered physical-flux difference at the half-time interface. -/
theorem richtmyerPredictor_eq_midpoint_sub_flux_jump {m : ℕ}
    (timeStep cellWidth : ℝ)
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (left right : Fin m → ℝ) (k : Fin m) :
    richtmyerPredictor timeStep cellWidth physicalFlux left right k =
      (left k + right k) / 2 -
        timeStep / (2 * cellWidth) *
          (physicalFlux right k - physicalFlux left k) := by
  simp [richtmyerPredictor, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The Richtmyer numerical flux applies the physical flux to the half-time
predicted interface state. -/
noncomputable def richtmyerFlux {m : ℕ}
    (timeStep cellWidth : ℝ)
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (left right : Fin m → ℝ) : Fin m → ℝ :=
  physicalFlux (richtmyerPredictor timeStep cellWidth
    physicalFlux left right)

/-- the physical flux evaluated at the predicted
half-time state is the numerical interface flux. -/
theorem richtmyerFlux_eq_physicalFlux_predictor {m : ℕ}
    (timeStep cellWidth : ℝ)
    (physicalFlux : (Fin m → ℝ) → (Fin m → ℝ))
    (left right : Fin m → ℝ) :
    richtmyerFlux timeStep cellWidth physicalFlux left right =
      physicalFlux (richtmyerPredictor timeStep cellWidth
        physicalFlux left right) := rfl

end NumStability
