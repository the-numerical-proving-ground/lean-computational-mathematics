/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.LinearFluxSplitting
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.SpectralFluctuations

/-!
# Linear Godunov interface flux

, and the relation express the same linear interface
flux using negative waves, positive waves, and split coefficient matrices.
-/

namespace NumStability

/-- The left-state representation of a linear interface flux. -/
noncomputable def linearGodunovFlux
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) (left right : Fin m → ℝ) : Fin m → ℝ :=
  coefficient.mulVec left +
    (negativeCoefficientPart eigenbasis waveSpeed).mulVec
      (right - left)

/-- physical flux of the left cell plus all
negative-speed Riemann waves. -/
theorem linearGodunovFlux_eq_left_flux_add_negative_waves
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ) (left right : Fin m → ℝ) :
    linearGodunovFlux coefficient eigenbasis waveSpeed left right =
      coefficient.mulVec left +
        ∑ p, negativeVelocity (waveSpeed p) •
          riemannWave eigenbasis left right p := by
  rw [linearGodunovFlux, negativeCoefficientPart_apply_jump_eq_negative_fluctuation]
  rfl

/-- the same interface flux from the right state,
subtracting all positive-speed Riemann waves. -/
theorem linearGodunovFlux_eq_right_flux_sub_positive_waves
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹)
    (left right : Fin m → ℝ) :
    linearGodunovFlux coefficient eigenbasis waveSpeed left right =
      coefficient.mulVec right -
        ∑ p, positiveVelocity (waveSpeed p) •
          riemannWave eigenbasis left right p := by
  rw [linearGodunovFlux]
  have hsum := signedCoefficientParts_sum_eq_coefficient coefficient eigenbasis waveSpeed hdiag
  rw [LinearFluxSplitting.left_eq_right coefficient
    (positiveCoefficientPart eigenbasis waveSpeed)
    (negativeCoefficientPart eigenbasis waveSpeed) hsum]
  rw [spectralFluctuations]
  rfl

/-- positive coefficient part acts on the left
cell state and negative part on the right cell state. -/
theorem linearGodunovFlux_eq_signed_coefficient_parts
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹)
    (left right : Fin m → ℝ) :
    linearGodunovFlux coefficient eigenbasis waveSpeed left right =
      (positiveCoefficientPart eigenbasis waveSpeed).mulVec left +
        (negativeCoefficientPart eigenbasis waveSpeed).mulVec right := by
  rw [linearGodunovFlux]
  exact LinearFluxSplitting.left_eq_split coefficient
    (positiveCoefficientPart eigenbasis waveSpeed)
    (negativeCoefficientPart eigenbasis waveSpeed)
    (signedCoefficientParts_sum_eq_coefficient coefficient eigenbasis waveSpeed hdiag) left right

/-- The split Godunov flux is consistent on an equal-state face. -/
theorem linearGodunovFlux_consistent
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹)
    (state : Fin m → ℝ) :
    linearGodunovFlux coefficient eigenbasis waveSpeed state state =
      coefficient.mulVec state := by
  rw [linearGodunovFlux_eq_signed_coefficient_parts coefficient eigenbasis waveSpeed hdiag]
  exact LinearFluxSplitting.split_consistent coefficient
    (positiveCoefficientPart eigenbasis waveSpeed)
    (negativeCoefficientPart eigenbasis waveSpeed)
    (signedCoefficientParts_sum_eq_coefficient coefficient eigenbasis waveSpeed hdiag) state

/-- The right-state formula for a numerical flux already identified
by the Riemann-wave formula. This isolates the algebraic rewrite
from the separate Riemann-interface trace assertion. -/
theorem linearGodunovFluxFrom49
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
    numericalFlux = coefficient.mulVec right -
      ∑ p, positiveVelocity (waveSpeed p) •
        riemannWave eigenbasis left right p := by
  rw [h49, ← linearGodunovFlux_eq_left_flux_add_negative_waves coefficient eigenbasis waveSpeed left right]
  exact linearGodunovFlux_eq_right_flux_sub_positive_waves coefficient eigenbasis waveSpeed hdiag left right

/-- The split-matrix formula, conditional on the Riemann-wave
representation of the selected numerical interface flux. -/
theorem linearGodunovFlux_spectral_sum_of_left_wave_representation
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
      (positiveCoefficientPart eigenbasis waveSpeed).mulVec left +
        (negativeCoefficientPart eigenbasis waveSpeed).mulVec right := by
  rw [h49, ← linearGodunovFlux_eq_left_flux_add_negative_waves coefficient eigenbasis waveSpeed left right]
  exact linearGodunovFlux_eq_signed_coefficient_parts coefficient eigenbasis waveSpeed hdiag left right

/-- Equal left and right states make the conditional flux formula
agree with the physical linear flux. -/
theorem linearFlux_consistent_from49
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (hdiag : coefficient =
      let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
      R * Matrix.diagonal waveSpeed * R⁻¹)
    (state numericalFlux : Fin m → ℝ)
    (h49 : numericalFlux = coefficient.mulVec state +
      ∑ p, negativeVelocity (waveSpeed p) •
        riemannWave eigenbasis state state p) :
    numericalFlux = coefficient.mulVec state := by
  rw [h49, ← linearGodunovFlux_eq_left_flux_add_negative_waves coefficient eigenbasis waveSpeed state state]
  exact linearGodunovFlux_consistent coefficient
    eigenbasis waveSpeed hdiag state

end NumStability
