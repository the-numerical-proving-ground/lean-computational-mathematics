/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.CharacteristicCoordinates

/-!
# Eigenvector reconstruction and wave superposition in

 and the algebraic reconstruction underlying, printed

-/

namespace NumStability

/-- Multiplying the characteristic coordinates by their eigenvector-column
matrix reconstructs the original state. -/
theorem reconstructState
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (q : Fin m → ℝ) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    R.mulVec (characteristicCoordinatesCharacteristicVariables eigenbasis q) = q := by
  change ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec
      (characteristicCoordinatesCharacteristicVariables eigenbasis q) = q
  rw [show characteristicCoordinatesCharacteristicVariables eigenbasis q =
      eigenbasis.equivFun q from
    characteristicCoordinates eigenbasis q]
  simpa only [Module.Basis.equivFun_apply, Pi.basisFun_repr] using!
    (Module.Basis.toMatrix_mulVec_repr eigenbasis
      (Pi.basisFun ℝ (Fin m)) q)

/-- Coordinates of a state assembled with the eigenvector-column matrix are
the original wave strengths. -/
theorem coordinatesOfReconstructed
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (w : Fin m → ℝ) :
    eigenbasis.equivFun
      (((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec w) = w := by
  let R : Matrix (Fin m) (Fin m) ℝ :=
    (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
  have h := Module.Basis.toMatrix_mulVec_repr eigenbasis
    (Pi.basisFun ℝ (Fin m)) (eigenbasis.equivFun.symm w)
  have heq : R.mulVec w = eigenbasis.equivFun.symm w := by
    simpa only [R, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply, Pi.basisFun_repr] using! h
  rw [← show R = (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis from rfl, heq]
  exact eigenbasis.equivFun.apply_symm_apply w

/-- Reassembling scalar characteristic solutions gives a solution of the
original constant-coefficient system. -/
theorem reconstructedSystem
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (eigenbasis p) =
      eigenvalues p • eigenbasis p)
    (w : ℝ → ℝ → (Fin m → ℝ))
    (hw : ∀ p x t, IsLinearAdvectionSolutionAt
      (fun ξ τ => w ξ τ p) (eigenvalues p) x t)
    (x t : ℝ) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    IsConstantCoefficientLinearSystemSolutionAt
      (fun ξ τ => R.mulVec (w ξ τ)) coefficient x t := by
  apply (constantCoefficientSystem_iff_eigenbasisAdvection
    coefficient eigenbasis eigenvalues heigen
    (fun ξ τ => ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec (w ξ τ))
    x t).2
  intro p
  simpa only [coordinatesOfReconstructed] using hw p x t

/-- If the initial characteristic variables are `R⁻¹ q°`, the reconstructed
state has initial trace `q°`. -/
theorem reconstructedInitial
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (initialState : ℝ → (Fin m → ℝ))
    (w : ℝ → ℝ → (Fin m → ℝ))
    (hinit : ∀ x, w x 0 =
      initialCharacteristicVariables eigenbasis initialState x)
    (x : ℝ) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    R.mulVec (w x 0) = initialState x := by
  change ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec (w x 0) =
    initialState x
  rw [hinit x]
  exact reconstructState eigenbasis (initialState x)

/--  as an initial-value construction: component advection
solutions assembled by `R` solve the original system and recover its data. -/
theorem reconstructedCauchySolution
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (eigenbasis p) =
      eigenvalues p • eigenbasis p)
    (initialState : ℝ → (Fin m → ℝ))
    (w : ℝ → ℝ → (Fin m → ℝ))
    (hw : ∀ p x t, IsLinearAdvectionSolutionAt
      (fun ξ τ => w ξ τ p) (eigenvalues p) x t)
    (hinit : ∀ x, w x 0 =
      initialCharacteristicVariables eigenbasis initialState x) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    (∀ x t, IsConstantCoefficientLinearSystemSolutionAt
      (fun ξ τ => R.mulVec (w ξ τ)) coefficient x t) ∧
      ∀ x, R.mulVec (w x 0) = initialState x := by
  constructor
  · intro x t
    exact reconstructedSystem coefficient eigenbasis eigenvalues
      heigen w hw x t
  · intro x
    exact reconstructedInitial eigenbasis initialState w hinit x

/-- every state is the sum of its characteristic wave
strengths times the corresponding right eigenvectors. -/
theorem eigenvectorSuperposition
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (q : ℝ → ℝ → (Fin m → ℝ)) (x t : ℝ) :
    q x t =
      ∑ p, (characteristicCoordinatesCharacteristicVariables eigenbasis (q x t) p) •
        eigenbasis p := by
  have hcoord := characteristicCoordinates eigenbasis (q x t)
  simpa only [characteristicCoordinatesCharacteristicVariables, hcoord] using
    (eigenbasis.sum_equivFun (q x t)).symm

/-- A chosen complete right-eigenvector family gives each state exactly one
set of wave strengths, namely its characteristic coordinates. -/
theorem uniqueEigenvectorExpansion
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (q : Fin m → ℝ) :
    ∃! amplitudes : Fin m → ℝ,
      ∑ p, amplitudes p • eigenbasis p = q := by
  refine ⟨characteristicCoordinatesCharacteristicVariables eigenbasis q, ?_, ?_⟩
  · simpa using
      (eigenvectorSuperposition eigenbasis (fun _ _ => q) 0 0).symm
  · intro amplitudes hamplitudes
    have hrepr : eigenbasis.equivFun.symm amplitudes = q := by
      simpa only [eigenbasis.equivFun_symm_apply] using hamplitudes
    have h := congrArg eigenbasis.equivFun hrepr
    have heq : amplitudes = eigenbasis.equivFun q := by
      simpa only [eigenbasis.equivFun.apply_symm_apply] using h
    simpa only [show characteristicCoordinatesCharacteristicVariables eigenbasis q =
      eigenbasis.equivFun q from
        characteristicCoordinates eigenbasis q] using heq


end NumStability
