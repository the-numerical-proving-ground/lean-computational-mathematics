/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.RiemannFourStateFan

/-!
# Linear Riemann wave jump

The decomposition is the linear Riemann result applied to the
neighboring old cell states. No second eigenvector-wave construction is made.
-/

namespace NumStability

/-- the jump between right and left old cell states equals
both the characteristic eigenvector sum and the sum of Riemann wave vectors. -/
theorem linearRiemannWaveJump
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (left right : Fin m → ℝ) :
    right - left =
        ∑ p, characteristicCoordinatesCharacteristicVariables eigenbasis (right - left) p •
          eigenbasis p ∧
      (∑ p, characteristicCoordinatesCharacteristicVariables eigenbasis (right - left) p •
          eigenbasis p) =
        ∑ p, riemannWave eigenbasis left right p := by
  have hcoords :
      (∑ p, characteristicCoordinatesCharacteristicVariables eigenbasis (right - left) p •
        eigenbasis p) = right - left :=
    (eigenvectorSuperposition eigenbasis
      (fun _ _ => right - left) 0 0).symm
  have hwaves := sumRiemannWaves eigenbasis left right
  exact ⟨hcoords.symm, hcoords.trans hwaves.symm⟩

end NumStability
