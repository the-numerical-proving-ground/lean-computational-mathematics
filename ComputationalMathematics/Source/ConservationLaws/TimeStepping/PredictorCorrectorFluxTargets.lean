/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.AffineRiemannFlux
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersPhysicalFluctuationsTarget
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.LinearGodunovFlux

/-!
Proof-free preparation only, not a compiled or admitted product module.

The two targets keep the original selected Burgers, scalar-affine and
complete-real-eigenbasis linear applications. The Burgers fan contributions
are actual integrals; the single-jump formula has its strict transonic
exception. Actual physical traces and time averages identify the flux, without
an arbitrary solver, supplied splitting identity or global mesh/CFL claim.
-/

open MeasureTheory
open scoped Topology

namespace NumStability

/-- The negative Burgers fluctuation identity in. -/
def BurgersPredictorPhysicalFluxTarget : Prop :=
  ∀ left right : ℝ,
    burgersFanShockMinusContribution left right =
      burgersPhysicalMinusFluctuation left right ∧
    burgersPhysicalMinusFluctuation left right =
      (if left < 0 ∧ 0 < right then -(left ^ 2) / 2
       else min 0 ((left + right) / 2) * (right - left)) ∧
    (∀ time : ℝ, 0 < time →
      (burgersSelectedField left right 0 time) ^ 2 / 2 =
        burgersPhysicalInterfaceFlux left right ∧
      burgersPhysicalInterfaceFlux left right =
        left ^ 2 / 2 + burgersFanShockMinusContribution left right) ∧
    (∀ duration : ℝ, 0 < duration →
      IntervalIntegrable (fun time =>
        (burgersSelectedField left right 0 time) ^ 2 / 2) volume 0 duration ∧
      (∫ time in (0 : ℝ)..duration,
        (burgersSelectedField left right 0 time) ^ 2 / 2) / duration =
          burgersPhysicalInterfaceFlux left right) ∧
    (right < left → left + right = 0 → ∀ representative : ℝ,
      representative = left ∨ representative = right →
      representative ^ 2 / 2 = burgersPhysicalInterfaceFlux left right ∧
      burgersFanShockMinusContribution left right = 0)

/-- The positive Burgers fluctuation identity in. -/
def BurgersCorrectorPhysicalFluxTarget : Prop :=
  ∀ left right : ℝ,
    burgersFanShockPlusContribution left right =
      burgersPhysicalPlusFluctuation left right ∧
    burgersPhysicalPlusFluctuation left right =
      (if left < 0 ∧ 0 < right then right ^ 2 / 2
       else max 0 ((left + right) / 2) * (right - left)) ∧
    (∀ time : ℝ, 0 < time →
      (burgersSelectedField left right 0 time) ^ 2 / 2 =
        burgersPhysicalInterfaceFlux left right ∧
      burgersPhysicalInterfaceFlux left right =
        right ^ 2 / 2 - burgersFanShockPlusContribution left right) ∧
    (∀ duration : ℝ, 0 < duration →
      IntervalIntegrable (fun time =>
        (burgersSelectedField left right 0 time) ^ 2 / 2) volume 0 duration ∧
      (∫ time in (0 : ℝ)..duration,
        (burgersSelectedField left right 0 time) ^ 2 / 2) / duration =
          burgersPhysicalInterfaceFlux left right) ∧
    (right < left → left + right = 0 → ∀ representative : ℝ,
      representative = left ∨ representative = right →
      representative ^ 2 / 2 = burgersPhysicalInterfaceFlux left right ∧
      burgersFanShockPlusContribution left right = 0)

/-- The negative fluctuation identity for a scalar affine flux. -/
def AffinePredictorPhysicalFluxTarget : Prop :=
  ∀ a b left right representative : ℝ,
    representative = left ∨ representative = right →
    let q := travelingWave (riemannData left representative right) a
    let f := fun state : ℝ => a * state + b
    let numericalFlux := if a < 0 then f right else f left
    (∀ time : ℝ, 0 < time → f (q 0 time) = numericalFlux) ∧
    numericalFlux = f left + min a 0 * (right - left) ∧
    numericalFlux - f left = min a 0 * (right - left) ∧
    (∀ duration : ℝ, 0 < duration →
      IntervalIntegrable (fun time => f (q 0 time)) volume 0 duration ∧
      (∫ time in (0 : ℝ)..duration, f (q 0 time)) / duration = numericalFlux)

/-- The positive fluctuation identity for a scalar affine flux. -/
def AffineCorrectorPhysicalFluxTarget : Prop :=
  ∀ a b left right representative : ℝ,
    representative = left ∨ representative = right →
    let q := travelingWave (riemannData left representative right) a
    let f := fun state : ℝ => a * state + b
    let numericalFlux := if a < 0 then f right else f left
    (∀ time : ℝ, 0 < time → f (q 0 time) = numericalFlux) ∧
    numericalFlux = f right - max a 0 * (right - left) ∧
    f right - numericalFlux = max a 0 * (right - left) ∧
    (∀ duration : ℝ, 0 < duration →
      IntervalIntegrable (fun time => f (q 0 time)) volume 0 duration ∧
      (∫ time in (0 : ℝ)..duration, f (q 0 time)) / duration = numericalFlux)

/-- The negative fluctuation identity for a linear system. -/
def LinearPredictorPhysicalFluxTarget : Prop :=
  ∀ m : ℕ, 0 < m →
    ∀ (coefficient : Matrix (Fin m) (Fin m) ℝ)
      (basis : Module.Basis (Fin m) ℝ (Fin m → ℝ)) (speeds : Fin m → ℝ),
    (∀ p, coefficient.mulVec (basis p) = speeds p • basis p) →
    ∀ left right representative : Fin m → ℝ,
    representative = left ∨ representative = right →
    let q := linearRiemannSolution basis speeds left representative right
    let numericalFlux := linearGodunovFlux coefficient basis speeds left right
    let fluctuation := waveFluctuationsNegativeFluctuation speeds
      (riemannWave basis left right)
    (∀ time : ℝ, 0 < time → coefficient.mulVec (q 0 time) = numericalFlux) ∧
    numericalFlux = coefficient.mulVec left + fluctuation ∧
    numericalFlux - coefficient.mulVec left = fluctuation ∧
    (negativeCoefficientPart basis speeds).mulVec (right - left) = fluctuation ∧
    (∀ duration : ℝ, 0 < duration →
      IntervalIntegrable (fun time => coefficient.mulVec (q 0 time)) volume 0 duration ∧
      oneDimensionalCellAverage (fun time => coefficient.mulVec (q 0 time)) 0 duration =
        numericalFlux)

/-- The positive fluctuation identity for a linear system. -/
def LinearCorrectorPhysicalFluxTarget : Prop :=
  ∀ m : ℕ, 0 < m →
    ∀ (coefficient : Matrix (Fin m) (Fin m) ℝ)
      (basis : Module.Basis (Fin m) ℝ (Fin m → ℝ)) (speeds : Fin m → ℝ),
    (∀ p, coefficient.mulVec (basis p) = speeds p • basis p) →
    ∀ left right representative : Fin m → ℝ,
    representative = left ∨ representative = right →
    let q := linearRiemannSolution basis speeds left representative right
    let numericalFlux := linearGodunovFlux coefficient basis speeds left right
    let fluctuation := waveFluctuationsPositiveFluctuation speeds
      (riemannWave basis left right)
    (∀ time : ℝ, 0 < time → coefficient.mulVec (q 0 time) = numericalFlux) ∧
    numericalFlux = coefficient.mulVec right - fluctuation ∧
    coefficient.mulVec right - numericalFlux = fluctuation ∧
    (positiveCoefficientPart basis speeds).mulVec (right - left) = fluctuation ∧
    (∀ duration : ℝ, 0 < duration →
      IntervalIntegrable (fun time => coefficient.mulVec (q 0 time)) volume 0 duration ∧
      oneDimensionalCellAverage (fun time => coefficient.mulVec (q 0 time)) 0 duration =
        numericalFlux)

/--  for Burgers, scalar affine fluxes and linear systems. -/
def PredictorPhysicalFluxSpecification : Prop :=
  BurgersPredictorPhysicalFluxTarget ∧
    AffinePredictorPhysicalFluxTarget ∧ LinearPredictorPhysicalFluxTarget

/--  for Burgers, scalar affine fluxes and linear systems. -/
def CorrectorPhysicalFluxSpecification : Prop :=
  BurgersCorrectorPhysicalFluxTarget ∧
    AffineCorrectorPhysicalFluxTarget ∧ LinearCorrectorPhysicalFluxTarget

end NumStability
