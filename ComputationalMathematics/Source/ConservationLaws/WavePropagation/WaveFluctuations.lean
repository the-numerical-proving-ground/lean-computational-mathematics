/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.WaveSpeedParts

/-!
# Wave fluctuations

Each fluctuation is the finite sum of wave jumps weighted by the appropriate
signed propagation speed. is the notation change from the
expanded wave update; its derivation from REA is a separate source claim.
-/

namespace NumStability

/-- Left-going fluctuation from a single interface, the first line of
. -/
noncomputable def waveFluctuationsNegativeFluctuation
    {m : ℕ} (waveSpeed : Fin m → ℝ)
    (wave : Fin m → (Fin m → ℝ)) : Fin m → ℝ :=
  ∑ p, negativeVelocity (waveSpeed p) • wave p

/-- Right-going fluctuation from a single interface, the second line of
. -/
noncomputable def waveFluctuationsPositiveFluctuation
    {m : ℕ} (waveSpeed : Fin m → ℝ)
    (wave : Fin m → (Fin m → ℝ)) : Fin m → ℝ :=
  ∑ p, positiveVelocity (waveSpeed p) • wave p

/--  introduces notation for the two signed wave sums. -/
theorem waveFluctuations
    {m : ℕ} (waveSpeed : Fin m → ℝ)
    (wave : Fin m → (Fin m → ℝ)) :
    waveFluctuationsNegativeFluctuation waveSpeed wave =
        ∑ p, negativeVelocity (waveSpeed p) • wave p ∧
      waveFluctuationsPositiveFluctuation waveSpeed wave =
        ∑ p, positiveVelocity (waveSpeed p) • wave p :=
  ⟨rfl, rfl⟩

/-- The result is equivalent to the expanded two-interface wave update:
the right-going waves enter from the left and left-going waves from the right. -/
theorem waveFluctuationUpdates_equivalent
    {m : ℕ} (timeStep cellWidth : ℝ)
    (oldState newState : Fin m → ℝ)
    (leftSpeed rightSpeed : Fin m → ℝ)
    (leftWave rightWave : Fin m → (Fin m → ℝ)) :
    (newState = oldState - (timeStep / cellWidth) •
      ((∑ p, positiveVelocity (leftSpeed p) • leftWave p) +
       (∑ p, negativeVelocity (rightSpeed p) • rightWave p))) ↔
      newState = oldState - (timeStep / cellWidth) •
        (waveFluctuationsPositiveFluctuation leftSpeed leftWave +
         waveFluctuationsNegativeFluctuation rightSpeed rightWave) :=
  Iff.rfl

end NumStability
