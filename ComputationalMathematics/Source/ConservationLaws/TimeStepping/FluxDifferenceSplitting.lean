/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.FluxDifferenceSplitting
import Mathlib.Algebra.Group.Pi.Basic

/-!
# General flux-difference splitting

 give the two descriptions of one numerical
interface flux. Their equality yields; the same split supplies the
two forms of the relation and conservation of finite-block updates.
-/

namespace NumStability

/-- derived from the two representations and
The stated relation of the same numerical flux. -/
theorem fluxDifferenceSplittingGeneral
    {m : ℕ} (physical leftGoing rightGoing numericalFlux : ℤ → (Fin m → ℝ))
    (h52 : ∀ i, numericalFlux i = physical (i - 1) + leftGoing i)
    (h53 : ∀ i, numericalFlux i = physical i - rightGoing i) :
    FluxDifferenceSplitting.IsSplit physical leftGoing rightGoing :=
  FluxDifferenceSplitting.isSplit_of_faceFlux_forms
    physical leftGoing rightGoing numericalFlux h52 h53

/-- the face flux has identical left-state and
right-state descriptions whenever holds. -/
theorem differenceSplitFlux_eq_physical_flux_offsets
    {m : ℕ} (physical leftGoing rightGoing : ℤ → (Fin m → ℝ))
    (hsplit : FluxDifferenceSplitting.IsSplit physical leftGoing rightGoing)
    (i : ℤ) :
    FluxDifferenceSplitting.faceFlux physical rightGoing i =
        physical i - rightGoing i ∧
      FluxDifferenceSplitting.faceFlux physical rightGoing i =
        physical (i - 1) + leftGoing i :=
  ⟨rfl, FluxDifferenceSplitting.faceFlux_eq_left
    physical leftGoing rightGoing hsplit i⟩

/-- Conservation claim following: summing a finite block of
wave-form updates cancels every interior interface flux. -/
theorem fluxSplittingConservation
    {m : ℕ} (scale : ℝ) (old : ℕ → (Fin m → ℝ))
    (physical leftGoing rightGoing : ℤ → (Fin m → ℝ))
    (hsplit : FluxDifferenceSplitting.IsSplit physical leftGoing rightGoing)
    (cellCount : ℕ) :
    Finset.sum (Finset.range cellCount)
      (fun i => old i - scale •
        (rightGoing (i : ℤ) + leftGoing ((i : ℤ) + 1))) =
      Finset.sum (Finset.range cellCount) old -
        scale • (FluxDifferenceSplitting.faceFlux physical rightGoing
          (cellCount : ℤ) -
          FluxDifferenceSplitting.faceFlux physical rightGoing 0) :=
  FluxDifferenceSplitting.sum_waveUpdates scale old
    physical leftGoing rightGoing hsplit cellCount

end NumStability
