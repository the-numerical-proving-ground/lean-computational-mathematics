/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.CauchySolution

/-!
# Domain of dependence for a constant-coefficient hyperbolic system

 and the following dependence assertion, raw
The characteristic-foot set may contain fewer than `m` distinct
points if some speeds coincide.
-/

namespace NumStability

/-- the set of all characteristic feet at the initial line
that reach `(X,T)` along one of the `m` characteristic families. -/
def domainOfDependence {m : ℕ} (speeds : Fin m → ℝ)
    (X T : ℝ) : Set ℝ :=
  Set.range (fun p => X - speeds p * T)

/-- The domain of dependence is finite because there are only `m` families. -/
theorem domainOfDependence_finite {m : ℕ}
    (speeds : Fin m → ℝ) (X T : ℝ) :
    (domainOfDependence speeds X T).Finite := by
  exact Set.finite_range _

/-- Agreement of two arbitrary initial profiles on the characteristic feet
forces their constructed solutions to agree at `(X,T)`. Values elsewhere
cannot affect that point. -/
theorem initialDataSolution_dependsOnDomain {m : ℕ}
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (speeds : Fin m → ℝ)
    (initialState₁ initialState₂ : ℝ → (Fin m → ℝ))
    (X T : ℝ)
    (hagree : ∀ x ∈ domainOfDependence speeds X T,
      initialState₁ x = initialState₂ x) :
    initialDataSolution eigenbasis speeds initialState₁ X T =
      initialDataSolution eigenbasis speeds initialState₂ X T := by
  have hprofiles :
      (fun p => initialCharacteristicVariables eigenbasis initialState₁
        (X - speeds p * T) p) =
      (fun p => initialCharacteristicVariables eigenbasis initialState₂
        (X - speeds p * T) p) := by
    funext p
    simp only [initialCharacteristicVariables,
      characteristicCoordinatesCharacteristicVariables]
    rw [hagree (X - speeds p * T) ⟨p, rfl⟩]
  simpa only [initialDataSolution] using
    congrArg (fun w => ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec w)
      hprofiles


end NumStability
