/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.AbsoluteSpectralMatrix
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.LinearGodunovFlux
import Mathlib.Tactic.Module

/-!
# Centered Roe flux

For a linear system the split interface flux can be written as a centered
physical flux minus an absolute-spectral jump correction.
-/

namespace NumStability

/-- The split linear flux equals a centered physical flux minus the
absolute-matrix correction. -/
theorem splitFlux_eq_centered
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹)
    (left right : Fin m → ℝ) :
    (positiveCoefficientPart eigenbasis waveSpeed).mulVec left +
      (negativeCoefficientPart eigenbasis waveSpeed).mulVec right =
        (1 / 2 : ℝ) •
          (coefficient.mulVec left + coefficient.mulVec right) -
        (1 / 2 : ℝ) •
          (absoluteCoefficient eigenbasis waveSpeed).mulVec
            (right - left) := by
  let positive := positiveCoefficientPart eigenbasis waveSpeed
  let negative := negativeCoefficientPart eigenbasis waveSpeed
  let absolute := absoluteCoefficient eigenbasis waveSpeed
  have hsum : positive + negative = coefficient :=
    signedCoefficientParts_sum_eq_coefficient coefficient eigenbasis waveSpeed hdiag
  have hdiff : positive - negative = absolute :=
    positive_sub_negative_eq_absolute eigenbasis waveSpeed
  have hleft : coefficient.mulVec left =
      positive.mulVec left + negative.mulVec left := by
    rw [← Matrix.add_mulVec, hsum]
  have hright : coefficient.mulVec right =
      positive.mulVec right + negative.mulVec right := by
    rw [← Matrix.add_mulVec, hsum]
  have habsolute : absolute.mulVec (right - left) =
      positive.mulVec right - positive.mulVec left -
        negative.mulVec right + negative.mulVec left := by
    rw [← hdiff, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_sub]
    abel
  rw [hleft, hright, habsolute]
  module

/-- conditional on the linear Riemann-wave interface
flux formula. -/
theorem roeFlux_eq_viscosity_form_of_left_wave_representation
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹)
    (left right numericalFlux : Fin m → ℝ)
    (h49 : numericalFlux = coefficient.mulVec left +
      ∑ p, negativeVelocity (waveSpeed p) •
        riemannWave eigenbasis left right p) :
    numericalFlux =
      (1 / 2 : ℝ) •
        (coefficient.mulVec left + coefficient.mulVec right) -
      (1 / 2 : ℝ) •
        (absoluteCoefficient eigenbasis waveSpeed).mulVec
          (right - left) := by
  rw [linearGodunovFlux_spectral_sum_of_left_wave_representation coefficient eigenbasis waveSpeed
    hdiag left right numericalFlux h49]
  exact splitFlux_eq_centered coefficient eigenbasis
    waveSpeed hdiag left right

/-- The absolute spectral action on a Riemann jump is the sum of its
waves weighted by the difference between positive and negative speeds. -/
theorem absoluteWaveAction
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) (left right : Fin m → ℝ) :
    (absoluteCoefficient eigenbasis waveSpeed).mulVec (right - left) =
      ∑ p, (positiveVelocity (waveSpeed p) -
        negativeVelocity (waveSpeed p)) •
          riemannWave eigenbasis left right p := by
  have h := spectralWaveAction eigenbasis
    (fun p => |waveSpeed p|) left right
  change (absoluteCoefficient eigenbasis waveSpeed).mulVec
      (right - left) =
    ∑ p, |waveSpeed p| •
      riemannWave eigenbasis left right p at h
  rw [h]
  apply Finset.sum_congr rfl
  intro p _
  have hs : positiveVelocity (waveSpeed p) -
      negativeVelocity (waveSpeed p) = |waveSpeed p| := by
    simpa only [positiveVelocity,
      negativeVelocity, zero_sub, abs_neg] using
      max_sub_min_eq_abs (waveSpeed p) 0
  rw [hs]

/-- the average of the two linear flux descriptions
with their signed-wave difference. -/
theorem roeFluxFrom49
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹)
    (left right numericalFlux : Fin m → ℝ)
    (h49 : numericalFlux = coefficient.mulVec left +
      ∑ p, negativeVelocity (waveSpeed p) •
        riemannWave eigenbasis left right p) :
    numericalFlux = (1 / 2 : ℝ) •
      ((coefficient.mulVec left + coefficient.mulVec right) -
        ∑ p, (positiveVelocity (waveSpeed p) -
          negativeVelocity (waveSpeed p)) •
            riemannWave eigenbasis left right p) := by
  rw [smul_sub]
  rw [← absoluteWaveAction eigenbasis waveSpeed left right]
  exact roeFlux_eq_viscosity_form_of_left_wave_representation coefficient eigenbasis
    waveSpeed hdiag left right numericalFlux h49

end NumStability
