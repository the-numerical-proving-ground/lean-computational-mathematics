/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticBoundary

/-!
# Piston and wall characteristic data

/. The piston prescribes velocity `epsilon`
at the left end of the unit tube; the right wall prescribes zero velocity.
-/

namespace NumStability

/-- The piston wall velocity for. -/
def pistonWallVelocity
    (velocity : ℝ → ℝ → ℝ) (epsilon : ℝ) : Prop :=
  ∀ t, 0 < t → velocity 0 t = epsilon ∧ velocity 1 t = 0

theorem boundaryVariables
    (density soundSpeed epsilon : ℝ)
    (hZ : acousticImpedance density soundSpeed ≠ 0)
    (pressure velocity : ℝ → ℝ → ℝ) :
    pistonWallVelocity velocity epsilon ↔
      (∀ t, 0 < t →
        acousticBoundaryVariables density soundSpeed
            (pressure 0 t) (velocity 0 t) 1 =
          2 * acousticImpedance density soundSpeed * epsilon -
            acousticBoundaryVariables density soundSpeed
              (pressure 0 t) (velocity 0 t) 0) ∧
      (∀ t, 0 < t →
        acousticBoundaryVariables density soundSpeed
            (pressure 1 t) (velocity 1 t) 0 =
          -acousticBoundaryVariables density soundSpeed
            (pressure 1 t) (velocity 1 t) 1) := by
  constructor
  · intro hv
    constructor
    · intro t ht
      have h := (hv t ht).1
      simp [acousticBoundaryVariables, h]
      ring
    · intro t ht
      have h := (hv t ht).2
      simp [acousticBoundaryVariables, h]
  · rintro ⟨hleft, hright⟩ t ht
    constructor
    · have hs := acousticBoundaryVariables_sum density soundSpeed
        (pressure 0 t) (velocity 0 t)
      rw [hleft t ht] at hs
      have hmul : acousticImpedance density soundSpeed *
          (velocity 0 t - epsilon) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hZ)
    · have hs := acousticBoundaryVariables_sum density soundSpeed
        (pressure 1 t) (velocity 1 t)
      rw [hright t ht] at hs
      have hmul : acousticImpedance density soundSpeed * velocity 1 t = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hZ

theorem initialBoundaryVariables
    (density soundSpeed initialPressure : ℝ) :
    acousticBoundaryVariables density soundSpeed initialPressure 0 =
      ![-initialPressure, initialPressure] := by
  ext i
  fin_cases i <;>
    simp [acousticBoundaryVariables]


end NumStability
