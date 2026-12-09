/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Diffusion.ScalarLWViscosityCancellation

/-!
# A precise scalar supporting artificial-viscosity result

This proof-free target binds the actual Richtmyer, Fick, conservative and upwind
objects. It selects a concrete possibility supporting the original artificial-
viscosity remark, with one-step interval and monotonicity guarantees. Broader
nonlinear/system remedies, TVD/iteration enhancements and the qualitative
comparison "more effectively" remain separate source content.
-/

namespace NumStability

/-- Exact cancellation to upwind and actual one-step scalar nonoscillation
controls for every positive speed/width and Courant weight in `[0, 1]`. -/
def ScalarLWViscosityCancellationSpecification : Prop :=
  ∀ speed timeStep cellWidth : ℝ,
    0 < speed → 0 < cellWidth →
    0 ≤ speed * timeStep / cellWidth → speed * timeStep / cellWidth ≤ 1 →
      0 ≤ scalarLWAddedViscosity speed timeStep cellWidth ∧
      (∀ left right : ℝ,
        scalarLWFaceFlux speed timeStep cellWidth left right =
          speed * left + speed / 2 * (1 - speed * timeStep / cellWidth) *
            (right - left) ∧
        scalarLWAddedDiffusiveFlux speed timeStep cellWidth left right =
          -(speed / 2) * (1 - speed * timeStep / cellWidth) * (right - left) ∧
        scalarLWCorrectedFaceFlux speed timeStep cellWidth left right =
          speed * left) ∧
      (∀ (old : ℤ → ℝ) (i : ℤ),
        scalarLWAddedDiffusiveFlux speed timeStep cellWidth
            (old (i - 1)) (old i) =
          diffusionInterfaceFlux
            (fun _ : ℤ => scalarLWAddedViscosity speed timeStep cellWidth)
            old cellWidth i ∧
        scalarLWCorrectedInterfaceFlux speed timeStep cellWidth old i =
          positiveUpwindInterfaceFlux speed old i ∧
        scalarLWCorrectedStep speed timeStep cellWidth old i =
          positiveUpwindStep timeStep cellWidth speed old i ∧
        scalarLWCorrectedStep speed timeStep cellWidth old i =
          (speed * timeStep / cellWidth) * old (i - 1) +
            (1 - speed * timeStep / cellWidth) * old i) ∧
      (∀ (old : ℤ → ℝ) (lower upper : ℝ),
        (∀ i : ℤ, lower ≤ old i ∧ old i ≤ upper) →
        ∀ i : ℤ,
          lower ≤ scalarLWCorrectedStep speed timeStep cellWidth old i ∧
            scalarLWCorrectedStep speed timeStep cellWidth old i ≤ upper) ∧
      (∀ old : ℤ → ℝ,
        (∀ i : ℤ, old i ≤ old (i + 1)) →
        ∀ i : ℤ,
          scalarLWCorrectedStep speed timeStep cellWidth old i ≤
            scalarLWCorrectedStep speed timeStep cellWidth old (i + 1)) ∧
      (∀ old : ℤ → ℝ,
        (∀ i : ℤ, old (i + 1) ≤ old i) →
        ∀ i : ℤ,
          scalarLWCorrectedStep speed timeStep cellWidth old (i + 1) ≤
            scalarLWCorrectedStep speed timeStep cellWidth old i)

end NumStability
