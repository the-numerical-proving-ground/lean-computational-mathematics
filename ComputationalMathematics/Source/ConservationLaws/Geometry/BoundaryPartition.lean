/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Geometry.MachBoundary

/-!
# Characteristic boundary coordinates and a linear left relation


-/

namespace NumStability

/-- The coordinates with negative characteristic speed. -/
def negativeSpeedCoordinates
    {n k : ℕ} (w : Fin (n + k) → ℝ) : Fin n → ℝ :=
  fun i => w (Fin.castAdd k i)

/-- The coordinates with positive characteristic speed. -/
def positiveSpeedCoordinates
    {n k : ℕ} (w : Fin (n + k) → ℝ) : Fin k → ℝ :=
  fun i => w (Fin.natAdd n i)

/-- A partition of characteristic indices by the sign of their speeds. -/
def IsBoundarySpeedSplit
    {n k : ℕ} (speeds : Fin (n + k) → ℝ) : Prop :=
  (∀ i : Fin n, speeds (Fin.castAdd k i) < 0) ∧
    (∀ i : Fin k, 0 < speeds (Fin.natAdd n i))

theorem characteristicBoundaryPartition
    {n k : ℕ} (w : Fin (n + k) → ℝ) :
    Fin.append (negativeSpeedCoordinates w)
      (positiveSpeedCoordinates w) = w := by
  exact Fin.append_castAdd_natAdd

theorem characteristicBoundaryPartition_ordered
    {n k : ℕ} (speeds : Fin (n + k) → ℝ)
    (hsplit : IsBoundarySpeedSplit speeds)
    (w : Fin (n + k) → ℝ) :
    Fin.append (negativeSpeedCoordinates w)
      (positiveSpeedCoordinates w) = w ∧
    (∀ i : Fin n, speeds (Fin.castAdd k i) < 0) ∧
    (∀ i : Fin k, 0 < speeds (Fin.natAdd n i)) := by
  exact ⟨characteristicBoundaryPartition w, hsplit.1, hsplit.2⟩

/-- A linear boundary condition imposed at the left endpoint. -/
def IsLeftLinearBoundary
    {n k : ℕ} (w : ℝ → ℝ → (Fin (n + k) → ℝ))
    (left : ℝ) (B₁ : Matrix (Fin k) (Fin n) ℝ)
    (g₁ : ℝ → Fin k → ℝ) : Prop :=
  ∀ t,
    positiveSpeedCoordinates (w left t) =
      B₁.mulVec (negativeSpeedCoordinates (w left t)) + g₁ t

theorem leftLinearBoundary_zero
    {n k : ℕ} (w : ℝ → ℝ → (Fin (n + k) → ℝ))
    (left : ℝ) (g₁ : ℝ → Fin k → ℝ) :
    IsLeftLinearBoundary w left 0 g₁ ↔
      ∀ t, positiveSpeedCoordinates (w left t) = g₁ t := by
  simp [IsLeftLinearBoundary]


end NumStability
