/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.WaveSuperposition
import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.RiemannData

/-!
# Characteristic coordinates of linear Riemann data

The constant left
and right states decompose into eigenvector strengths; each coordinate is a
two-state step transported at its own characteristic speed. Both printed step
formulas leave the value on their jump ray unspecified.
-/

namespace NumStability

/-- decompose both Riemann states in the fixed right-
eigenvector basis. -/
theorem riemannStates_decompose
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (left right : Fin m → ℝ) :
    left = ∑ p, (characteristicCoordinatesCharacteristicVariables eigenbasis left p) • eigenbasis p ∧
    right = ∑ p, (characteristicCoordinatesCharacteristicVariables eigenbasis right p) • eigenbasis p := by
  exact ⟨eigenvectorSuperposition eigenbasis (fun _ _ => left) 0 0,
    eigenvectorSuperposition eigenbasis (fun _ _ => right) 0 0⟩

/-- the pth characteristic coordinate has the two printed
initial values on the strict half-lines. -/
theorem riemannCharacteristicData
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (initialState : ℝ → (Fin m → ℝ)) (left right : Fin m → ℝ)
    (hdata : IsRiemannData initialState left right) (p : Fin m) :
    IsRiemannData
      (fun x => initialCharacteristicVariables eigenbasis initialState x p)
      (characteristicCoordinatesCharacteristicVariables eigenbasis left p)
      (characteristicCoordinatesCharacteristicVariables eigenbasis right p) := by
  constructor
  · intro x hx
    simp only [initialCharacteristicVariables, hdata.1 x hx]
  · intro x hx
    simp only [initialCharacteristicVariables, hdata.2 x hx]

/-- the pth characteristic coordinate transports its
two-state initial profile at speed `speeds p`. -/
theorem riemannCharacteristicPropagation
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (speeds : Fin m → ℝ)
    (initialState : ℝ → (Fin m → ℝ)) (left right : Fin m → ℝ)
    (hdata : IsRiemannData initialState left right) (p : Fin m) :
    (∀ x t, x - speeds p * t < 0 →
      initialCharacteristicVariables eigenbasis initialState
        (x - speeds p * t) p =
        characteristicCoordinatesCharacteristicVariables eigenbasis left p) ∧
    (∀ x t, 0 < x - speeds p * t →
      initialCharacteristicVariables eigenbasis initialState
        (x - speeds p * t) p =
        characteristicCoordinatesCharacteristicVariables eigenbasis right p) := by
  have hstep := riemannCharacteristicData eigenbasis initialState left right hdata p
  exact ⟨fun x t hx => hstep.1 _ hx, fun x t hx => hstep.2 _ hx⟩


end NumStability
