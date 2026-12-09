/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.SignedSpectralMatrices
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.WaveFluctuations
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.RiemannFourStateFan

/-!
# Spectral fluctuations

The signed coefficient matrices act on a Riemann jump by scaling each
characteristic wave with the corresponding signed propagation speed.
-/

namespace NumStability

/-- The eigenvector-column matrix assembles coordinates as a finite sum of
scaled eigenvectors. -/
private theorem basisMatrix_mulVec_eq_sum
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (coordinates : Fin m → ℝ) :
    ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec coordinates =
      ∑ p, coordinates p • eigenbasis p := by
  have h := Module.Basis.toMatrix_mulVec_repr eigenbasis
    (Pi.basisFun ℝ (Fin m)) (eigenbasis.equivFun.symm coordinates)
  have heq :
      ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec coordinates =
        eigenbasis.equivFun.symm coordinates := by
    simpa only [← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply, Pi.basisFun_repr] using! h
  rw [heq, eigenbasis.equivFun_symm_apply]

/-- A diagonal speed operator in characteristic coordinates acts on the
Riemann jump by weighting the already defined waves. -/
theorem spectralWaveAction
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (speedPart : Fin m → ℝ) (left right : Fin m → ℝ) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    (R * Matrix.diagonal speedPart * R⁻¹).mulVec (right - left) =
      ∑ p, speedPart p • riemannWave eigenbasis left right p := by
  dsimp only
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [basisMatrix_mulVec_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.mulVec_diagonal]
  have hwave := (waveStrength_fromJump eigenbasis left right).2.2 p |>.2
  simp only [riemannWave]
  rw [← hwave]
  simp only [characteristicCoordinatesCharacteristicVariables, mul_smul]

/-- the positive spectral part of the coefficient matrix
applied to a jump equals the right-going fluctuation from that interface. -/
theorem spectralFluctuations
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) (left right : Fin m → ℝ) :
    (positiveCoefficientPart eigenbasis waveSpeed).mulVec (right - left) =
      waveFluctuationsPositiveFluctuation waveSpeed
        (riemannWave eigenbasis left right) := by
  simpa only [positiveCoefficientPart,
    positiveEigenvalueDiagonal,
    waveFluctuationsPositiveFluctuation] using
    spectralWaveAction eigenbasis
      (fun p => positiveVelocity (waveSpeed p)) left right

/-- the negative spectral part gives the left-going
fluctuation from the same interface. -/
theorem negativeCoefficientPart_apply_jump_eq_negative_fluctuation
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) (left right : Fin m → ℝ) :
    (negativeCoefficientPart eigenbasis waveSpeed).mulVec (right - left) =
      waveFluctuationsNegativeFluctuation waveSpeed
        (riemannWave eigenbasis left right) := by
  simpa only [negativeCoefficientPart,
    negativeEigenvalueDiagonal,
    waveFluctuationsNegativeFluctuation] using
    spectralWaveAction eigenbasis
      (fun p => negativeVelocity (waveSpeed p)) left right

end NumStability
