/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.PositiveSpeedUpwind
import Mathlib.Tactic.Ring

/-!
# Signed upwind waves

Left and right jumps represent the waves entering a cell from its neighboring
interfaces. Splitting a constant velocity into positive and negative parts
combines the two one-sided updates in a single conservative flux.
-/

namespace NumStability

/-- Jump crossing the left face of cell `i`. -/
def leftWaveJump (cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  cellAverage i - cellAverage (i - 1)

/-- positive-speed upwind update in left-wave form. -/
theorem upwindWavePropagation
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) (hvelocity : 0 < velocity) :
    positiveUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - velocity * timeStep / cellWidth *
        leftWaveJump cellAverage i := by
  simpa only [leftWaveJump] using
    positiveUpwindStep_eq_backward_difference timeStep cellWidth velocity cellAverage i hvelocity

/-- Positive and negative parts of the constant advection velocity, as in
. -/
noncomputable def positiveVelocity (velocity : ℝ) : ℝ := max velocity 0
noncomputable def negativeVelocity (velocity : ℝ) : ℝ := min velocity 0

/-- exposing both sign-split velocity definitions. -/
theorem positive_and_negative_velocity_eq_max_min (velocity : ℝ) :
    positiveVelocity velocity = max velocity 0 ∧
      negativeVelocity velocity = min velocity 0 := ⟨rfl, rfl⟩

/-- Combined signed upwind flux at the left face of cell `i`. -/
noncomputable def signedUpwindInterfaceFlux
    (velocity : ℝ) (cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  positiveVelocity velocity * cellAverage (i - 1) +
    negativeVelocity velocity * cellAverage i

/-- the positive and negative velocity parts acting on the
left and right cell values respectively. -/
theorem signedUpwindInterfaceFlux_eq_split_velocity
    (velocity : ℝ) (cellAverage : ℤ → ℝ) (i : ℤ) :
    signedUpwindInterfaceFlux velocity cellAverage i =
      negativeVelocity velocity * cellAverage i +
        positiveVelocity velocity * cellAverage (i - 1) := by
  simp only [signedUpwindInterfaceFlux]
  ring

/-- negative-speed flux uses the right cell at the left
interface of cell `i`. -/
theorem signedUpwindInterfaceFlux_eq_right_state_of_neg
    (velocity : ℝ) (hvelocity : velocity < 0)
    (cellAverage : ℤ → ℝ) (i : ℤ) :
    signedUpwindInterfaceFlux velocity cellAverage i =
      velocity * cellAverage i := by
  simp [signedUpwindInterfaceFlux,
    positiveVelocity, negativeVelocity,
    max_eq_right hvelocity.le, min_eq_left hvelocity.le]

/-- The conservative step using the signed upwind interface flux. -/
noncomputable def upwindWavePropagationSignedUpwindStep
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  conservativeFluxDifferenceUpdateInt (timeStep / cellWidth) cellAverage
    (signedUpwindInterfaceFlux velocity cellAverage) i

/-- Jump crossing the right face of cell `i`. -/
def rightWaveJump (cellAverage : ℤ → ℝ) (i : ℤ) : ℝ :=
  cellAverage (i + 1) - cellAverage i

/-- one combined wave-propagation update for velocities of
either sign. -/
theorem signedUpwindStep_eq_weighted_wave_jumps
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) :
    upwindWavePropagationSignedUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - timeStep / cellWidth *
        (positiveVelocity velocity *
            leftWaveJump cellAverage i +
          negativeVelocity velocity *
            rightWaveJump cellAverage i) := by
  simp only [upwindWavePropagationSignedUpwindStep,
    conservativeFluxDifferenceUpdateInt, smul_eq_mul,
    signedUpwindInterfaceFlux, leftWaveJump,
    rightWaveJump, add_sub_cancel_right]
  ring

/-- for negative velocity the right one-sided difference
enters the cell update. -/
theorem signedUpwindStep_eq_forward_difference_of_neg
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) (hvelocity : velocity < 0) :
    upwindWavePropagationSignedUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - velocity * timeStep / cellWidth *
        (cellAverage (i + 1) - cellAverage i) := by
  simp only [upwindWavePropagationSignedUpwindStep,
    conservativeFluxDifferenceUpdateInt, smul_eq_mul]
  rw [signedUpwindInterfaceFlux_eq_right_state_of_neg velocity hvelocity cellAverage (i + 1),
    signedUpwindInterfaceFlux_eq_right_state_of_neg velocity hvelocity cellAverage i]
  ring

/-- the same negative-speed update as a right-wave change. -/
theorem signedUpwindStep_eq_right_wave_jump_of_neg
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ) (hvelocity : velocity < 0) :
    upwindWavePropagationSignedUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - velocity * timeStep / cellWidth *
        rightWaveJump cellAverage i := by
  simpa only [rightWaveJump] using
    signedUpwindStep_eq_forward_difference_of_neg timeStep cellWidth velocity cellAverage i hvelocity

/-- the signed Courant weight lies in `[-1,0]` for
negative velocity when the scalar CFL number is at most one. -/
theorem negative_upwind_courant_number_mem_Icc
    (timeStep cellWidth velocity : ℝ)
    (htime : 0 < timeStep) (hwidth : 0 < cellWidth)
    (hvelocity : velocity < 0)
    (hcfl : scalarCourantNumber timeStep cellWidth velocity ≤ 1) :
    -1 ≤ velocity * timeStep / cellWidth ∧
      velocity * timeStep / cellWidth ≤ 0 := by
  have hnonpos : velocity * timeStep / cellWidth ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hvelocity.le htime.le) hwidth.le
  have habs : |velocity * timeStep / cellWidth| ≤ 1 := by
    simpa only [scalarCourantNumber] using hcfl
  exact ⟨(abs_le.mp habs).1, hnonpos⟩

/--  on the source's positive space and forward-time mesh.
The underlying algebraic identity is `signedUpwindStep_eq_forward_difference_of_neg`. -/
theorem upwindWavePropagationPhysical
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ)
    (_htime : 0 < timeStep) (_hwidth : 0 < cellWidth) (hvelocity : velocity < 0) :
    upwindWavePropagationSignedUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - velocity * timeStep / cellWidth *
        (cellAverage (i + 1) - cellAverage i) :=
  signedUpwindStep_eq_forward_difference_of_neg timeStep cellWidth velocity cellAverage i hvelocity

/--  on the source's positive space and forward-time mesh. -/
theorem signedUpwindStep_eq_physical_right_wave_jump_of_neg
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ)
    (_htime : 0 < timeStep) (_hwidth : 0 < cellWidth) (hvelocity : velocity < 0) :
    upwindWavePropagationSignedUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - velocity * timeStep / cellWidth *
        rightWaveJump cellAverage i :=
  signedUpwindStep_eq_right_wave_jump_of_neg timeStep cellWidth velocity cellAverage i hvelocity

/--  on the source's positive space and forward-time mesh,
for either sign of the constant velocity. -/
theorem signedUpwindStep_eq_physical_weighted_wave_jumps
    (timeStep cellWidth velocity : ℝ)
    (cellAverage : ℤ → ℝ) (i : ℤ)
    (_htime : 0 < timeStep) (_hwidth : 0 < cellWidth) :
    upwindWavePropagationSignedUpwindStep timeStep cellWidth velocity cellAverage i =
      cellAverage i - timeStep / cellWidth *
        (positiveVelocity velocity * leftWaveJump cellAverage i +
          negativeVelocity velocity * rightWaveJump cellAverage i) :=
  signedUpwindStep_eq_weighted_wave_jumps timeStep cellWidth velocity cellAverage i

end NumStability
