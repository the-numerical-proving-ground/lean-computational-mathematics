/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.SignedSpectralMatrices

/-!
# Absolute spectral matrix

The absolute-value matrix of a diagonalizable linear system has the
absolute characteristic speeds on its diagonal. It equals the difference
between the positive and negative spectral parts.
-/

namespace NumStability

/-- The diagonal matrix of absolute characteristic speeds. -/
noncomputable def absoluteEigenvalueDiagonal
    {m : ℕ} (waveSpeed : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun p => |waveSpeed p|)

/-- The absolute-value matrix formed in the eigenvector basis. -/
noncomputable def absoluteCoefficient
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
  R * absoluteEigenvalueDiagonal waveSpeed * R⁻¹

/-- |A| is R|Λ|R⁻¹, with |Λ| diagonal in
the absolute characteristic speeds. -/
theorem absoluteSpectralMatrix
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    absoluteEigenvalueDiagonal waveSpeed =
        Matrix.diagonal (fun p => |waveSpeed p|) ∧
      absoluteCoefficient eigenbasis waveSpeed =
        R * Matrix.diagonal (fun p => |waveSpeed p|) * R⁻¹ :=
  ⟨rfl, rfl⟩

/-- The absolute spectral matrix is the positive coefficient part minus
the negative coefficient part. -/
theorem positive_sub_negative_eq_absolute
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) :
    positiveCoefficientPart eigenbasis waveSpeed -
      negativeCoefficientPart eigenbasis waveSpeed =
        absoluteCoefficient eigenbasis waveSpeed := by
  simp only [positiveCoefficientPart,
    negativeCoefficientPart,
    absoluteCoefficient]
  rw [← sub_mul, ← mul_sub]
  have hdiag :
      positiveEigenvalueDiagonal waveSpeed -
        negativeEigenvalueDiagonal waveSpeed =
          absoluteEigenvalueDiagonal waveSpeed := by
    unfold positiveEigenvalueDiagonal
      negativeEigenvalueDiagonal
      absoluteEigenvalueDiagonal
    rw [Matrix.diagonal_sub]
    congr 1
    funext p
    simpa only [positiveVelocity,
      negativeVelocity, zero_sub, abs_neg] using
      max_sub_min_eq_abs (waveSpeed p) 0
  rw [hdiag]

end NumStability
