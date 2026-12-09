/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Geometry.BoundaryPartition
import ComputationalMathematics.Source.ConservationLaws.Advection.CharacteristicCoordinates

/-!
# Periodic boundary conditions for a linear hyperbolic system

The same
fixed eigenbasis is used at both ends of the spatial interval.
-/

namespace NumStability

/-- The periodic boundary condition identifies the full state at both
ends of the interval at every nonnegative boundary time. -/
def IsPeriodicBoundary
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ)) (a b : ℝ) : Prop :=
  ∀ t, 0 ≤ t → q a t = q b t

/-- periodic state data are exactly the paired incoming and
outgoing characteristic data at opposite ends. -/
theorem periodicBoundary_characteristic
    {n k : ℕ} (eigenbasis : Module.Basis (Fin (n + k)) ℝ (Fin (n + k) → ℝ))
    (q : ℝ → ℝ → (Fin (n + k) → ℝ)) (a b : ℝ) :
    IsPeriodicBoundary q a b ↔
      (∀ t, 0 ≤ t →
        positiveSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q a t)) =
          positiveSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q b t))) ∧
      (∀ t, 0 ≤ t →
        negativeSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q b t)) =
          negativeSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q a t))) := by
  constructor
  · intro h
    exact ⟨fun t ht => by rw [h t ht], fun t ht => by rw [h t ht]⟩
  · rintro ⟨hpos, hneg⟩ t ht
    have hw : characteristicCoordinatesCharacteristicVariables eigenbasis (q a t) =
        characteristicCoordinatesCharacteristicVariables eigenbasis (q b t) := by
      rw [← characteristicBoundaryPartition
        (characteristicCoordinatesCharacteristicVariables eigenbasis (q a t)),
        ← characteristicBoundaryPartition
          (characteristicCoordinatesCharacteristicVariables eigenbasis (q b t))]
      congr 1
      · exact (hneg t ht).symm
      · exact hpos t ht
    have ha : characteristicCoordinatesCharacteristicVariables eigenbasis (q a t) =
        eigenbasis.equivFun (q a t) := by
      simpa only [characteristicCoordinatesCharacteristicVariables] using
        (characteristicCoordinates eigenbasis (q a t))
    have hb : characteristicCoordinatesCharacteristicVariables eigenbasis (q b t) =
        eigenbasis.equivFun (q b t) := by
      simpa only [characteristicCoordinatesCharacteristicVariables] using
        (characteristicCoordinates eigenbasis (q b t))
    exact eigenbasis.equivFun.injective (ha ▸ hb ▸ hw)

/-- The source's incoming/outgoing reading of the relation, under its
noncharacteristic ordering of negative followed by positive speeds. -/
@[nolint unusedArguments]
theorem periodicBoundary_characteristicSplit
    {n k : ℕ} (eigenbasis : Module.Basis (Fin (n + k)) ℝ (Fin (n + k) → ℝ))
    (speeds : Fin (n + k) → ℝ)
    (_hsplit : IsBoundarySpeedSplit speeds)
    (q : ℝ → ℝ → (Fin (n + k) → ℝ)) (a b : ℝ) :
    IsPeriodicBoundary q a b ↔
      (∀ t, 0 ≤ t →
        positiveSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q a t)) =
          positiveSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q b t))) ∧
      (∀ t, 0 ≤ t →
        negativeSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q b t)) =
          negativeSpeedCoordinates
            (characteristicCoordinatesCharacteristicVariables eigenbasis (q a t))) :=
  periodicBoundary_characteristic eigenbasis q a b


end NumStability
