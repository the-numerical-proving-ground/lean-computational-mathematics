/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.VariableCoefficientConservationForm
import ComputationalMathematics.Source.ConservationLaws.TimeStepping.UpwindInterpretations
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.GeneralWaveUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wave updates beyond flux differencing

The variable-coefficient example has no local conservative
flux for the unchanged state. The signed-wave update still has a definition
for spatially and state-dependent speeds. Its consistency and convergence for
a chosen problem require separate analysis.
-/

namespace NumStability

/-- Direct wave-propagation update for a system, using incoming signed
Riemann waves at the two cell faces. No state-only physical flux is an
argument, so the same formula is available for nonconservative systems. -/
noncomputable def directWavePropagationStep
    {m : ℕ} (scale : ℝ) (old : ℤ → (Fin m → ℝ))
    (waveSpeed : ℤ → Fin m → ℝ)
    (wave : ℤ → Fin m → (Fin m → ℝ)) (i : ℤ) : Fin m → ℝ :=
  old i - scale •
    (waveFluctuationsPositiveFluctuation (waveSpeed i) (wave i) +
      waveFluctuationsNegativeFluctuation (waveSpeed (i + 1)) (wave (i + 1)))

/-- In a conservative problem whose Riemann waves resolve the flux jump,
the direct wave step agrees with the selected flux-difference update. This
connects the flux-free generalization back to the method. -/
theorem directWavePropagationStep_eq_conservative
    {m : ℕ} (flux : (Fin m → ℝ) → (Fin m → ℝ))
    (old : ℤ → (Fin m → ℝ))
    (waveSpeed : ℤ → Fin m → ℝ)
    (wave : ℤ → Fin m → (Fin m → ℝ))
    (hriemann : ∀ j, flux (old j) - flux (old (j - 1)) =
      ∑ p, waveSpeed j p • wave j p)
    (scale : ℝ) (i : ℤ) :
    conservativeFluxDifferenceUpdateInt scale old
        (fun j => generalFluctuationFlux
          (fun k => flux (old k))
          (fun k => waveFluctuationsNegativeFluctuation (waveSpeed k) (wave k)) j) i =
      directWavePropagationStep scale old waveSpeed wave i := by
  simpa only [directWavePropagationStep,
    waveFluctuationsPositiveFluctuation, waveFluctuationsNegativeFluctuation] using
    generalWaveUpdate flux old waveSpeed wave hriemann scale i

/-- The signed-wave update with a speed evaluated at the current cell and
state. It uses neighboring waves directly and needs no physical flux
function. -/
noncomputable def nonconservativeWaveStep
    (timeStep cellWidth : ℝ)
    (speed : ℤ → ℝ → ℝ) (cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  cellAverage i - timeStep / cellWidth *
    (positiveVelocity (speed i (cellAverage i)) *
        leftWaveJump cellAverage i +
      negativeVelocity (speed i (cellAverage i)) *
        rightWaveJump cellAverage i)

/-- For a uniform speed, the flux-free signed-wave formula coincides with
the already proved conservative upwind formula. -/
theorem nonconservativeWaveStep_constantSpeed
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) :
    nonconservativeWaveStep timeStep cellWidth
        (fun _ _ => velocity) cellAverage i =
      upwindWavePropagationSignedUpwindStep timeStep cellWidth velocity
        cellAverage i := by
  rw [signedUpwindStep_eq_weighted_wave_jumps]
  rfl

/-- Direct wave updates preserve a constant state even when the supplied
speed varies with position and state. -/
theorem nonconservativeWaveStep_constantState
    (timeStep cellWidth value : ℝ) (speed : ℤ → ℝ → ℝ) (i : ℤ) :
    nonconservativeWaveStep timeStep cellWidth
        speed (fun _ => value) i = value := by
  simp [nonconservativeWaveStep,
    leftWaveJump, rightWaveJump]

/-- At a cell with positive local speed, the direct wave update reuses the
upwind convex-combination theorem with that cell's speed. -/
theorem nonconservativeWaveStep_localConvex
    (timeStep cellWidth : ℝ) (speed : ℤ → ℝ → ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ)
    (hvelocity : 0 < speed i (cellAverage i))
    (hcfl : IsPositiveUpwindCFL timeStep cellWidth
      (speed i (cellAverage i))) :
    ∃ weight : ℝ, 0 ≤ weight ∧ weight ≤ 1 ∧
      nonconservativeWaveStep timeStep cellWidth
          speed cellAverage i =
        weight * cellAverage (i - 1) + (1 - weight) * cellAverage i := by
  have heq : nonconservativeWaveStep timeStep cellWidth
        speed cellAverage i =
      positiveUpwindStep timeStep cellWidth
        (speed i (cellAverage i)) cellAverage i := by
    rw [positiveUpwindStep_eq_backward_difference timeStep cellWidth
      (speed i (cellAverage i)) cellAverage i hvelocity]
    simp only [nonconservativeWaveStep,
      leftWaveJump, rightWaveJump,
      positiveVelocity, negativeVelocity,
      max_eq_left hvelocity.le, min_eq_right hvelocity.le,
      zero_mul, add_zero]
    ring
  rw [heq]
  exact upwindConvexCombination timeStep cellWidth
    (speed i (cellAverage i)) cellAverage i hvelocity hcfl

/-- Under the local positive-speed CFL bound, the variable-speed wave step
lies between its two incoming cell values. -/
theorem nonconservativeWaveStep_localBounds
    (timeStep cellWidth : ℝ) (speed : ℤ → ℝ → ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) (lower upper : ℝ)
    (hvelocity : 0 < speed i (cellAverage i))
    (hcfl : IsPositiveUpwindCFL timeStep cellWidth
      (speed i (cellAverage i)))
    (hleft : lower ≤ cellAverage (i - 1) ∧ cellAverage (i - 1) ≤ upper)
    (hcurrent : lower ≤ cellAverage i ∧ cellAverage i ≤ upper) :
    lower ≤ nonconservativeWaveStep timeStep cellWidth
        speed cellAverage i ∧
      nonconservativeWaveStep timeStep cellWidth
        speed cellAverage i ≤ upper := by
  obtain ⟨weight, hw0, hw1, hstep⟩ :=
    nonconservativeWaveStep_localConvex
      timeStep cellWidth speed cellAverage i hvelocity hcfl
  rw [hstep]
  have hrest : 0 ≤ 1 - weight := by linarith
  have hloleft := mul_nonneg hw0 (sub_nonneg.mpr hleft.1)
  have hlocurrent := mul_nonneg hrest (sub_nonneg.mpr hcurrent.1)
  have hupleft := mul_nonneg hw0 (sub_nonneg.mpr hleft.2)
  have hupcurrent := mul_nonneg hrest (sub_nonneg.mpr hcurrent.2)
  constructor <;> nlinarith

/-- A smooth positive hyperbolic variable coefficient with no local flux
for the unchanged state is available from the existing result;
the direct signed-wave step remains a well-defined local operation for its
sampled speeds. -/
theorem nonconservative_variableCoefficient_witness :
    ∃ coefficient : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) coefficient ∧
      (∀ x, 0 < coefficient x) ∧
      (∀ x, IsRealHyperbolicMatrix (constantCoefficientScalarMatrix (coefficient x))) ∧
      ¬ ∃ flux : ℝ → ℝ → ℝ, RepresentsScalarTransportFlux coefficient flux :=
  exists_hyperbolic_variableCoefficient_without_localFlux

end NumStability
