/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Geometry.BoundaryPartition
import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticCharacteristics

/-!
# Acoustic wall reflection and outflow boundary data

 and the closed-wall and outflow conditions of
The `B₁ = 1` statement in is refuted by a
concrete closed-wall state; its corrected coefficient is `-1`.
-/

namespace NumStability

/-- The velocity condition at a closed tube end. -/
def closedTubeVelocity
    (velocity : ℝ → ℝ → ℝ) (left right : ℝ) : Prop :=
  ∀ t, velocity left t = 0 ∧ velocity right t = 0

/-- The characteristic variables for the acoustic boundary problem. -/
def acousticBoundaryVariables
    (density soundSpeed pressure velocity : ℝ) : Fin 2 → ℝ :=
  ![-pressure + acousticImpedance density soundSpeed * velocity,
    pressure + acousticImpedance density soundSpeed * velocity]

theorem acousticBoundaryVariables_normalization
    (density soundSpeed pressure velocity : ℝ)
    (hZ : 0 < acousticImpedance density soundSpeed) :
    acousticWaveStrengths density soundSpeed pressure velocity =
      ![acousticBoundaryVariables density soundSpeed pressure velocity 0 /
          (2 * acousticImpedance density soundSpeed),
        acousticBoundaryVariables density soundSpeed pressure velocity 1 /
          (2 * acousticImpedance density soundSpeed)] := by
  simpa only [acousticBoundaryVariables, Matrix.cons_val_zero,
    Matrix.cons_val_one] using
    (ConservationLaws.acousticWaveStrengthsFormula
      density soundSpeed pressure velocity hZ)

theorem acousticBoundaryVariables_sum
    (density soundSpeed pressure velocity : ℝ) :
    acousticBoundaryVariables density soundSpeed pressure velocity 0 +
      acousticBoundaryVariables density soundSpeed pressure velocity 1 =
      2 * acousticImpedance density soundSpeed * velocity := by
  simp [acousticBoundaryVariables]
  ring

theorem closedTube_reflection
    (density soundSpeed : ℝ)
    (hZ : acousticImpedance density soundSpeed ≠ 0)
    (pressure velocity : ℝ → ℝ → ℝ) (left right : ℝ) :
    closedTubeVelocity velocity left right ↔
      (∀ t,
        acousticBoundaryVariables density soundSpeed
          (pressure left t) (velocity left t) 1 =
          -acousticBoundaryVariables density soundSpeed
            (pressure left t) (velocity left t) 0) ∧
      (∀ t,
        acousticBoundaryVariables density soundSpeed
          (pressure right t) (velocity right t) 0 =
          -acousticBoundaryVariables density soundSpeed
            (pressure right t) (velocity right t) 1) := by
  constructor
  · intro hv
    constructor
    · intro t
      have h := (hv t).1
      simp [acousticBoundaryVariables, h]
    · intro t
      have h := (hv t).2
      simp [acousticBoundaryVariables, h]
  · rintro ⟨hleft, hright⟩ t
    constructor
    · have hs := acousticBoundaryVariables_sum density soundSpeed
        (pressure left t) (velocity left t)
      rw [hleft t] at hs
      have hzero : 2 * acousticImpedance density soundSpeed * velocity left t = 0 := by
        linarith
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hZ)
    · have hs := acousticBoundaryVariables_sum density soundSpeed
        (pressure right t) (velocity right t)
      rw [hright t] at hs
      have hzero : 2 * acousticImpedance density soundSpeed * velocity right t = 0 := by
        linarith
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hZ)

theorem closedTube_correctedLeftCoefficient
    (density soundSpeed pressure : ℝ) :
    acousticBoundaryVariables density soundSpeed pressure 0 1 =
      (-1 : ℝ) *
        acousticBoundaryVariables density soundSpeed pressure 0 0 := by
  simp [acousticBoundaryVariables]

theorem closedTube_printedLeftCoefficient_false :
    acousticBoundaryVariables 1 1 1 0 1 ≠
      (1 : ℝ) * acousticBoundaryVariables 1 1 1 0 0 := by
  norm_num [acousticBoundaryVariables, acousticImpedance]

theorem rightAcousticOutflow
    (density soundSpeed pressure velocity : ℝ) :
    acousticBoundaryVariables density soundSpeed pressure velocity 0 = 0 ↔
      pressure = acousticImpedance density soundSpeed * velocity := by
  simp [acousticBoundaryVariables]
  constructor <;> intro h <;> linarith

/-- At a reflecting wall, reversing velocity and preserving pressure turns an
incident left-going wave into a right-going wave at the same impedance. -/
theorem acoustic_reflectedPressure_eq_impedance_mul_velocity
    (impedance incidentPressure incidentVelocity reflectedPressure reflectedVelocity : ℝ)
    (hincident : incidentPressure = -impedance * incidentVelocity)
    (hpressure : reflectedPressure = incidentPressure)
    (hvelocity : reflectedVelocity = -incidentVelocity) :
    reflectedPressure = impedance * reflectedVelocity := by
  rw [hpressure, hincident, hvelocity, neg_mul, mul_neg]

end NumStability
