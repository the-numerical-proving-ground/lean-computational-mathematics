/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticFluxMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Acoustic characteristic shifts

At zero background velocity and unit sound-speed CFL, the right-going
invariant comes from the left neighboring cell and the left-going
invariant from the right neighboring cell. Reconstructing pressure and
particle velocity gives the displayed exact cell-average formulas.
-/

namespace NumStability

/-- The acoustics spectral split at zero background velocity. -/
theorem acousticMatrices_zeroBackground
    (density soundSpeed : ℝ) (hspeed : 0 < soundSpeed)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    let Z := acousticImpedance density soundSpeed
    acousticPositiveMatrix density soundSpeed 0 =
        !![soundSpeed / 2, Z * soundSpeed / 2;
           soundSpeed / (2 * Z), soundSpeed / 2] ∧
      acousticNegativeMatrix density soundSpeed 0 =
        !![-soundSpeed / 2, Z * soundSpeed / 2;
           soundSpeed / (2 * Z), -soundSpeed / 2] := by
  obtain ⟨hplus, hminus⟩ :=
    acousticMatrices density soundSpeed 0 himpedance
  constructor
  · simpa [max_eq_left hspeed.le, max_eq_right (neg_nonpos.mpr hspeed.le)] using hplus
  · simpa [min_eq_left (neg_nonpos.mpr hspeed.le), min_eq_right hspeed.le] using hminus

/-- The right-going acoustic characteristic combination. -/
def acousticRightCharacteristic
    (impedance : ℝ) (state : Fin 2 → ℝ) : ℝ :=
  state 0 + impedance * state 1

/-- The left-going acoustic characteristic combination. -/
def acousticLeftCharacteristic
    (impedance : ℝ) (state : Fin 2 → ℝ) : ℝ :=
  state 0 - impedance * state 1

/-- Reconstruct the unit-CFL update from characteristic values shifted
from the left and right neighboring cells. -/
noncomputable def acousticUnitShiftStep
    (impedance : ℝ) (old : ℤ → (Fin 2 → ℝ)) (i : ℤ) : Fin 2 → ℝ :=
  ![(acousticRightCharacteristic impedance (old (i - 1)) +
       acousticLeftCharacteristic impedance (old (i + 1))) / 2,
     (acousticRightCharacteristic impedance (old (i - 1)) -
       acousticLeftCharacteristic impedance (old (i + 1))) /
       (2 * impedance)]

/-- The pressure formula obtained from the two characteristic shifts. -/
theorem acousticUnitShift_pressure
    (impedance : ℝ) (old : ℤ → (Fin 2 → ℝ)) (i : ℤ) :
    acousticUnitShiftStep impedance old i 0 =
      (old (i - 1) 0 + old (i + 1) 0 +
        impedance * (old (i - 1) 1 - old (i + 1) 1)) / 2 := by
  simp [acousticUnitShiftStep,
    acousticRightCharacteristic,
    acousticLeftCharacteristic]
  ring

/-- The particle-velocity formula obtained from the two shifts. -/
theorem acousticUnitShift_velocity
    (impedance : ℝ) (himpedance : impedance ≠ 0)
    (old : ℤ → (Fin 2 → ℝ)) (i : ℤ) :
    acousticUnitShiftStep impedance old i 1 =
      (old (i - 1) 1 + old (i + 1) 1) / 2 +
        (old (i - 1) 0 - old (i + 1) 0) / (2 * impedance) := by
  simp [acousticUnitShiftStep,
    acousticRightCharacteristic,
    acousticLeftCharacteristic]
  field_simp
  ring

/-- The numerical update advances the right-going invariant by one cell. -/
theorem acousticUnitShift_rightCharacteristic
    (impedance : ℝ) (himpedance : impedance ≠ 0)
    (old : ℤ → (Fin 2 → ℝ)) (i : ℤ) :
    acousticRightCharacteristic impedance
        (acousticUnitShiftStep impedance old i) =
      acousticRightCharacteristic impedance (old (i - 1)) := by
  simp [acousticRightCharacteristic,
    acousticLeftCharacteristic,
    acousticUnitShiftStep]
  field_simp
  ring

/-- The left-going invariant advances by one cell from the right. -/
theorem acousticUnitShift_leftCharacteristic
    (impedance : ℝ) (himpedance : impedance ≠ 0)
    (old : ℤ → (Fin 2 → ℝ)) (i : ℤ) :
    acousticLeftCharacteristic impedance
        (acousticUnitShiftStep impedance old i) =
      acousticLeftCharacteristic impedance (old (i + 1)) := by
  simp [acousticRightCharacteristic,
    acousticLeftCharacteristic,
    acousticUnitShiftStep]
  field_simp
  ring

/-- At `c Δt = Δx`, the acoustic spectral-fluctuation update built from
the actual split matrices is the characteristic one-cell shift. -/
theorem acousticSplitStep_unitCFL
    (density soundSpeed timeStep cellWidth : ℝ)
    (hspeed : 0 < soundSpeed) (hwidth : 0 < cellWidth)
    (himpedance : acousticImpedance density soundSpeed ≠ 0)
    (hcfl : soundSpeed * timeStep = cellWidth)
    (old : ℤ → (Fin 2 → ℝ)) (i : ℤ) :
    old i - (timeStep / cellWidth) •
        ((acousticPositiveMatrix density soundSpeed 0).mulVec
            (old i - old (i - 1)) +
          (acousticNegativeMatrix density soundSpeed 0).mulVec
            (old (i + 1) - old i)) =
      acousticUnitShiftStep
        (acousticImpedance density soundSpeed) old i := by
  have hratio : timeStep / cellWidth = 1 / soundSpeed := by
    apply (div_eq_iff hwidth.ne').mpr
    field_simp [hspeed.ne']
    nlinarith [hcfl]
  obtain ⟨hplus, hminus⟩ :=
    acousticMatrices_zeroBackground density soundSpeed
      hspeed himpedance
  rw [hratio, hplus, hminus]
  funext k
  fin_cases k <;>
    simp [acousticUnitShiftStep,
      acousticRightCharacteristic,
      acousticLeftCharacteristic,
      dotProduct, Fin.sum_univ_two,
      Pi.sub_apply, smul_eq_mul] <;>
    field_simp [hspeed.ne', himpedance] <;> ring

end NumStability
