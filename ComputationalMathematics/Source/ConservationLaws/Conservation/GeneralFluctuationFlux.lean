/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.FluxDifferenceSplitting
import Mathlib.Algebra.Group.Pi.Basic

/-!
# General Fluctuation Flux

For a general conservation law, the numerical interface flux can be
defined using the left physical flux and left-going fluctuation. The
right-state formula is equivalent when the fluctuations split the
physical-flux difference.
-/

namespace NumStability

/-- The numerical flux selected by the left-state formula. -/
def generalFluctuationFlux
    {m : ℕ} (physical leftGoing : ℤ → (Fin m → ℝ))
    (i : ℤ) : Fin m → ℝ :=
  physical (i - 1) + leftGoing i

/-- left physical flux plus the left-going interface
fluctuation, for an arbitrary conservation-law flux field. -/
theorem generalFluctuationFlux_eq_left_flux_add_left_going
    {m : ℕ} (physical leftGoing : ℤ → (Fin m → ℝ)) (i : ℤ) :
    generalFluctuationFlux physical leftGoing i =
      physical (i - 1) + leftGoing i := rfl

/-- under the flux-difference splitting, the
same selected face flux equals right physical flux minus its
right-going interface fluctuation. -/
theorem generalFluctuationFlux_eq_right_flux_sub_right_going
    {m : ℕ} (physical leftGoing rightGoing : ℤ → (Fin m → ℝ))
    (hsplit : FluxDifferenceSplitting.IsSplit physical leftGoing rightGoing)
    (i : ℤ) :
    generalFluctuationFlux physical leftGoing i =
      physical i - rightGoing i := by
  rw [generalFluctuationFlux]
  exact (FluxDifferenceSplitting.faceFlux_eq_left
    physical leftGoing rightGoing hsplit i).symm

end NumStability
