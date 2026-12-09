/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.LinearRiemannTraceFlux
import ComputationalMathematics.Source.ConservationLaws.TimeStepping.FluxVectorSplitting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear flux-difference and flux-vector splitting

The selected certified linear Riemann flux equals the positive-matrix
left flux plus negative-matrix right flux. A nonlinear face flux can
give a valid flux-difference split without any statewise additive
flux-vector split; this exhibits the scope of the linear equivalence.
-/

namespace NumStability

/-- The actual selected linear Riemann face flux has the split-matrix
representation, for arbitrary left and right states. -/
theorem selectedLinearFlux_eq_vectorSplit
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (hcoefficient : IsRealHyperbolicMatrix coefficient)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (eigenbasis p) =
      waveSpeed p • eigenbasis p)
    (left right : Fin m → ℝ) :
    let method := linearRectangleRiemannInterfaceFluxMethod coefficient
      hcoefficient eigenbasis waveSpeed heigen
    method.numericalFluxFromInformation
        (method.extractInformation (method.solve ⟨left, right⟩ trivial)) =
      (positiveCoefficientPart eigenbasis waveSpeed).mulVec left +
        (negativeCoefficientPart eigenbasis waveSpeed).mulVec right := by
  have hdiag := (ConservationLaws.realEigenbasisDiagonalization
    coefficient waveSpeed eigenbasis heigen).2
  apply linearGodunovFlux_spectral_sum_of_left_wave_representation coefficient eigenbasis waveSpeed
    hdiag left right _
  simpa only using linearRiemannTraceFluxSelected coefficient
    hcoefficient eigenbasis waveSpeed heigen left right

/-- For every old cell array, the selected linear Riemann method and
its flux-vector splitting produce identical face fluxes and hence
identical conservative updates. -/
theorem linearSplittingEquivalence
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (hcoefficient : IsRealHyperbolicMatrix coefficient)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (waveSpeed : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (eigenbasis p) =
      waveSpeed p • eigenbasis p)
    (old : ℤ → (Fin m → ℝ)) (scale : ℝ) (i : ℤ) :
    let method := linearRectangleRiemannInterfaceFluxMethod coefficient
      hcoefficient eigenbasis waveSpeed heigen
    let selected := rectangleRiemannInterfaceFlux method old (fun _ => trivial)
    let positive : ℤ → (Fin m → ℝ) := fun j =>
      (positiveCoefficientPart eigenbasis waveSpeed).mulVec (old j)
    let negative : ℤ → (Fin m → ℝ) := fun j =>
      (negativeCoefficientPart eigenbasis waveSpeed).mulVec (old j)
    (∀ j, selected j = FluxVectorSplitting.faceFlux positive negative j) ∧
      conservativeFluxDifferenceUpdateInt scale old selected i =
        conservativeFluxDifferenceUpdateInt scale old
          (FluxVectorSplitting.faceFlux positive negative) i := by
  dsimp only
  have hface (j : ℤ) :
      rectangleRiemannInterfaceFlux
          (linearRectangleRiemannInterfaceFluxMethod coefficient
            hcoefficient eigenbasis waveSpeed heigen)
          old (fun _ => trivial) j =
        FluxVectorSplitting.faceFlux
          (fun k => (positiveCoefficientPart
            eigenbasis waveSpeed).mulVec (old k))
          (fun k => (negativeCoefficientPart
            eigenbasis waveSpeed).mulVec (old k)) j := by
    change (linearRectangleRiemannInterfaceFluxMethod coefficient
        hcoefficient eigenbasis waveSpeed heigen).numericalFluxFromInformation
      ((linearRectangleRiemannInterfaceFluxMethod coefficient
        hcoefficient eigenbasis waveSpeed heigen).extractInformation
        ((linearRectangleRiemannInterfaceFluxMethod coefficient
          hcoefficient eigenbasis waveSpeed heigen).solve
          ⟨old (j - 1), old j⟩ trivial)) = _
    exact selectedLinearFlux_eq_vectorSplit coefficient
      hcoefficient eigenbasis waveSpeed heigen (old (j - 1)) (old j)
  constructor
  · exact hface
  · simp only [conservativeFluxDifferenceUpdateInt,
      hface]

/-- An explicit nonlinear conservation-law flux and consistent
two-state numerical face flux. -/
def nonlinearPhysicalFlux (state : ℝ) : ℝ := state ^ 2

def nonlinearFaceFlux (left right : ℝ) : ℝ := left * right

/-- The nonlinear face flux is a valid flux-difference split: the
two directional effects sum to the physical-flux jump. -/
theorem nonlinearFaceFlux_isDifferenceSplit
    (left right : ℝ) :
    nonlinearPhysicalFlux right -
        nonlinearPhysicalFlux left =
      (nonlinearFaceFlux left right -
          nonlinearPhysicalFlux left) +
        (nonlinearPhysicalFlux right -
          nonlinearFaceFlux left right) ∧
      nonlinearFaceFlux left right =
        nonlinearPhysicalFlux left +
          (nonlinearFaceFlux left right -
            nonlinearPhysicalFlux left) := by
  constructor <;> ring

/-- No positive-left/negative-right statewise vector splitting can
represent the nonlinear two-state product face flux. -/
theorem nonlinearFaceFlux_notVectorSplit :
    ¬ ∃ positive negative : ℝ → ℝ,
      ∀ left right : ℝ,
        nonlinearFaceFlux left right =
          positive left + negative right := by
  rintro ⟨positive, negative, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [nonlinearFaceFlux, zero_mul, mul_zero,
    one_mul] at h00 h01 h10 h11
  linarith

end NumStability
