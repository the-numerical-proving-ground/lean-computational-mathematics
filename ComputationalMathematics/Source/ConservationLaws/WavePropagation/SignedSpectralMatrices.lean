/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.WaveSpeedParts
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.RealHyperbolicDiagonalization

/-!
# Signed spectral matrices

The wave speeds are split by the same max/min operations as, then
conjugated by the existing right-eigenvector matrix. Their sum recovers the
original coefficient matrix under its diagonalization.
-/

namespace NumStability

/-- Positive wave-speed diagonal matrix of the relation. -/
noncomputable def positiveEigenvalueDiagonal
    {m : ℕ} (waveSpeed : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun p => positiveVelocity (waveSpeed p))

/-- Negative wave-speed diagonal matrix of the relation. -/
noncomputable def negativeEigenvalueDiagonal
    {m : ℕ} (waveSpeed : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun p => negativeVelocity (waveSpeed p))

/-- the two signed diagonal matrices contain the
positive and negative eigenvalue parts, respectively. -/
theorem signedSpectralMatrices
    {m : ℕ} (waveSpeed : Fin m → ℝ) :
    positiveEigenvalueDiagonal waveSpeed =
        Matrix.diagonal (fun p => max (waveSpeed p) 0) ∧
      negativeEigenvalueDiagonal waveSpeed =
        Matrix.diagonal (fun p => min (waveSpeed p) 0) := ⟨rfl, rfl⟩

/-- The positive-speed part of the coefficient matrix in the relation. -/
noncomputable def positiveCoefficientPart
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
  R * positiveEigenvalueDiagonal waveSpeed * R⁻¹

/-- The negative-speed part of the coefficient matrix in the relation. -/
noncomputable def negativeCoefficientPart
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
  R * negativeEigenvalueDiagonal waveSpeed * R⁻¹

/--  exposes both spectral conjugations. -/
theorem signedCoefficientParts_eq_spectral_conjugations
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    positiveCoefficientPart eigenbasis waveSpeed =
        R * positiveEigenvalueDiagonal waveSpeed * R⁻¹ ∧
      negativeCoefficientPart eigenbasis waveSpeed =
        R * negativeEigenvalueDiagonal waveSpeed * R⁻¹ := ⟨rfl, rfl⟩

/-- Positive and negative spectral diagonals add back to the unsplit
eigenvalue diagonal. -/
theorem signedEigenvalueDiagonals_sum
    {m : ℕ} (waveSpeed : Fin m → ℝ) :
    positiveEigenvalueDiagonal waveSpeed +
      negativeEigenvalueDiagonal waveSpeed =
        Matrix.diagonal waveSpeed := by
  unfold positiveEigenvalueDiagonal
    negativeEigenvalueDiagonal
  rw [Matrix.diagonal_add]
  congr 1
  funext p
  simp only [positiveVelocity, negativeVelocity]
  exact max_add_min (waveSpeed p) 0 |>.trans (add_zero _)

/-- the two signed spectral pieces sum to the original
coefficient matrix when its eigenbasis diagonalization is fixed. -/
theorem signedCoefficientParts_sum_eq_coefficient
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹) :
    positiveCoefficientPart eigenbasis waveSpeed +
      negativeCoefficientPart eigenbasis waveSpeed = coefficient := by
  simp only [positiveCoefficientPart,
    negativeCoefficientPart]
  rw [← add_mul, ← mul_add,
    signedEigenvalueDiagonals_sum]
  exact hdiag.symm

end NumStability
