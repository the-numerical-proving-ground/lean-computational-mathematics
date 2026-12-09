/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.CauchySolution
import ComputationalMathematics.Analysis.PartialDifferentialEquations.Transport.UniformAdvection

/-!
# Simple waves in

/. A single characteristic family may vary
while the other initial characteristic components remain constant. The
constructed solution then propagates as one translated vector profile.
-/

namespace NumStability

/-- Initial data for an `i`-simple wave have constant characteristic
coordinates in every family other than `i`. -/
def IsSimpleWaveInitialData
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (i : Fin m) (initialState : ℝ → (Fin m → ℝ)) : Prop :=
  ∃ constants : Fin m → ℝ,
    ∀ p, p ≠ i → ∀ x,
      initialCharacteristicVariables eigenbasis initialState x p =
        constants p

/-- The second equality of the relation: an `i`-simple wave is the initial vector
profile translated at the `i`th characteristic speed. -/
theorem simpleWave_translatedInitialState
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (initialState : ℝ → (Fin m → ℝ)) (i : Fin m)
    (hsimple : IsSimpleWaveInitialData eigenbasis i initialState)
    (x t : ℝ) :
    initialDataSolution eigenbasis eigenvalues initialState x t =
      initialState (x - eigenvalues i * t) := by
  obtain ⟨constants, hconstant⟩ := hsimple
  have hcoord :
      (fun p => initialCharacteristicVariables eigenbasis initialState
        (x - eigenvalues p * t) p) =
      initialCharacteristicVariables eigenbasis initialState
        (x - eigenvalues i * t) := by
    funext p
    by_cases hpi : p = i
    · subst p
      rfl
    · rw [hconstant p hpi (x - eigenvalues p * t),
          hconstant p hpi (x - eigenvalues i * t)]
  change ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec
    (fun p => initialCharacteristicVariables eigenbasis initialState
      (x - eigenvalues p * t) p) = _
  rw [hcoord]
  exact reconstructState eigenbasis
    (initialState (x - eigenvalues i * t))

/-- The first equality of the relation: one transported component and constant
components in all other eigenvector directions. -/
theorem simpleWave_superposition
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (initialState : ℝ → (Fin m → ℝ)) (i : Fin m)
    (constants : Fin m → ℝ)
    (hconstant : ∀ p, p ≠ i → ∀ x,
      initialCharacteristicVariables eigenbasis initialState x p =
        constants p)
    (x t : ℝ) :
    initialDataSolution eigenbasis eigenvalues initialState x t =
      (initialCharacteristicVariables eigenbasis initialState
        (x - eigenvalues i * t) i) • eigenbasis i +
      ∑ p ∈ Finset.univ.erase i, constants p • eigenbasis p := by
  rw [simpleWave_translatedInitialState eigenbasis eigenvalues
    initialState i ⟨constants, hconstant⟩ x t]
  have hsum := eigenvectorSuperposition eigenbasis
    (fun _ _ => initialState (x - eigenvalues i * t)) 0 0
  change initialState (x - eigenvalues i * t) =
    ∑ p, (initialCharacteristicVariables eigenbasis initialState
      (x - eigenvalues i * t) p) • eigenbasis p at hsum
  rw [hsum, ← Finset.add_sum_erase Finset.univ
    (fun p => (initialCharacteristicVariables eigenbasis initialState
      (x - eigenvalues i * t) p) • eigenbasis p) (Finset.mem_univ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [hconstant p (Finset.ne_of_mem_erase hp)
    (x - eigenvalues i * t)]

/-- The simple-wave construction is uniformly transported even when its
initial data are nonsmooth. -/
theorem simpleWave_uniformAdvection
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (initialState : ℝ → (Fin m → ℝ)) (i : Fin m)
    (hsimple : IsSimpleWaveInitialData eigenbasis i initialState) :
    IsUniformAdvection
      (initialDataSolution eigenbasis eigenvalues initialState)
      (eigenvalues i) := by
  intro x t
  rw [simpleWave_translatedInitialState eigenbasis eigenvalues
    initialState i hsimple (x + eigenvalues i * t) t,
    simpleWave_translatedInitialState eigenbasis eigenvalues
      initialState i hsimple x 0]
  simp

/-- With differentiable initial data, the simple-wave construction satisfies
the vector advection equation `qₜ + λⁱqₓ = 0`. -/
theorem simpleWave_classicalAdvection
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (initialState : ℝ → (Fin m → ℝ)) (i : Fin m)
    (hsimple : IsSimpleWaveInitialData eigenbasis i initialState)
    (hdiff : Differentiable ℝ initialState) :
    IsLinearAdvectionSolution
      (initialDataSolution eigenbasis eigenvalues initialState)
      (eigenvalues i) := by
  have hu := simpleWave_uniformAdvection
    eigenbasis eigenvalues initialState i hsimple
  apply hu.isLinearAdvectionSolution
  have hzero :
      (fun x => initialDataSolution eigenbasis eigenvalues
        initialState x 0) = initialState := by
    funext x
    simpa using simpleWave_translatedInitialState
      eigenbasis eigenvalues initialState i hsimple x 0
  rw [hzero]
  exact hdiff


end NumStability
