/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.CauchySolution
import ComputationalMathematics.Source.ConservationLaws.Geometry.PeriodicBoundary
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Periodic Cauchy data and boundary traces

This is the direct periodicity part of on /raw PDF
. It applies to the explicit whole-line initial-data solution, even
when the initial profile is not differentiable.
-/

namespace NumStability

/-- Periodicity of the whole-line initial state with spatial period `period`. -/
def IsPeriodicInitialState
    {m : ℕ} (initialState : ℝ → (Fin m → ℝ)) (period : ℝ) : Prop :=
  ∀ x, initialState (x + period) = initialState x

/-- Repeat interval data on the half-open cell `[a,b)` using the canonical
interval-modulo map. Values at the seam agree when the endpoint data agree. -/
noncomputable def periodicExtension
    {m : ℕ} (initialState : ℝ → (Fin m → ℝ))
    (a b : ℝ) (hab : a < b) : ℝ → (Fin m → ℝ) :=
  fun x => initialState (toIcoMod (sub_pos.mpr hab) a x)

theorem periodicExtension_periodic
    {m : ℕ} (initialState : ℝ → (Fin m → ℝ))
    (a b : ℝ) (hab : a < b) :
    IsPeriodicInitialState
      (periodicExtension initialState a b hab) (b - a) := by
  intro x
  exact congrArg initialState ((toIcoMod_periodic (sub_pos.mpr hab) a) x)

theorem periodicExtension_agrees_halfOpen
    {m : ℕ} (initialState : ℝ → (Fin m → ℝ))
    (a b : ℝ) (hab : a < b) (x : ℝ)
    (hx : a ≤ x ∧ x < b) :
    periodicExtension initialState a b hab x = initialState x := by
  unfold periodicExtension
  have hcell : x ∈ Set.Ico a (a + (b - a)) := by
    simpa only [Set.mem_Ico, show a + (b - a) = b by ring] using hx
  rw [(toIcoMod_eq_self (sub_pos.mpr hab)).mpr hcell]

theorem periodicExtension_agrees_closed
    {m : ℕ} (initialState : ℝ → (Fin m → ℝ))
    (a b : ℝ) (hab : a < b)
    (hcompat : initialState a = initialState b)
    (x : ℝ) (hx : a ≤ x ∧ x ≤ b) :
    periodicExtension initialState a b hab x = initialState x := by
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · exact periodicExtension_agrees_halfOpen
      initialState a b hab x ⟨hx.1, hlt⟩
  · subst x
    have ha : toIcoMod (sub_pos.mpr hab) a a = a :=
      (toIcoMod_eq_self (sub_pos.mpr hab)).mpr
        (by simpa [Set.mem_Ico] using (show a ≤ a ∧ a < b from ⟨le_refl a, hab⟩))
    have hperiod := (toIcoMod_periodic (sub_pos.mpr hab) a) a
    have hb : toIcoMod (sub_pos.mpr hab) a b = a := by
      simpa only [show a + (b - a) = b by ring, ha] using hperiod
    simp [periodicExtension, hb, hcompat]

/-- If the supplied whole-line initial data are already periodic, repeating
their restriction to one cell recovers exactly the same global profile. -/
theorem periodicExtension_eq_of_periodic
    {m : ℕ} (initialState : ℝ → (Fin m → ℝ))
    (a b : ℝ) (hab : a < b)
    (hperiodic : IsPeriodicInitialState initialState (b - a)) :
    periodicExtension initialState a b hab = initialState := by
  funext x
  unfold periodicExtension
  obtain ⟨_, z, hx⟩ := (toIcoMod_eq_iff (sub_pos.mpr hab)).mp
    (show toIcoMod (sub_pos.mpr hab) a x =
      toIcoMod (sub_pos.mpr hab) a x from rfl)
  have hper : Function.Periodic initialState (b - a) := hperiodic
  calc
    initialState (toIcoMod (sub_pos.mpr hab) a x) =
        initialState (toIcoMod (sub_pos.mpr hab) a x + z • (b - a)) :=
      (hper.zsmul z _).symm
    _ = initialState x := congrArg initialState hx.symm

/-- Translating periodic initial data along each characteristic preserves the
same spatial period in the constructed Cauchy solution. -/
theorem initialDataSolution_periodic
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (initialState : ℝ → (Fin m → ℝ)) (period : ℝ)
    (hperiodic : IsPeriodicInitialState initialState period) :
    ∀ x t,
      initialDataSolution eigenbasis eigenvalues initialState
          (x + period) t =
        initialDataSolution eigenbasis eigenvalues initialState x t := by
  intro x t
  unfold initialDataSolution
  apply congrArg (fun f : Fin m → ℝ =>
    ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec f)
  funext p
  unfold initialCharacteristicVariables
  have hx : x + period - eigenvalues p * t =
      (x - eigenvalues p * t) + period := by ring
  rw [hx, hperiodic (x - eigenvalues p * t)]

/-- The whole-line solution from periodic initial data satisfies the paired
boundary values at the endpoints of one spatial period. -/
theorem initialDataSolution_periodicBoundary
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (initialState : ℝ → (Fin m → ℝ)) (a b : ℝ)
    (hperiodic : IsPeriodicInitialState initialState (b - a)) :
    IsPeriodicBoundary
      (initialDataSolution eigenbasis eigenvalues initialState) a b := by
  intro t _
  have h := initialDataSolution_periodic eigenbasis eigenvalues
    initialState (b - a) hperiodic a t
  have hab : a + (b - a) = b := by ring
  rw [hab] at h
  exact h.symm

/-- Every differentiable whole-line Cauchy solution with this constant
eigenbasis agrees with the explicitly translated initial data. -/
theorem periodicCauchy_unique
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (eigenbasis p) =
      eigenvalues p • eigenbasis p)
    (initialState : ℝ → (Fin m → ℝ))
    (q : ℝ → ℝ → (Fin m → ℝ))
    (hq : Differentiable ℝ (Function.uncurry q))
    (hpde : ∀ x t, IsConstantCoefficientLinearSystemSolutionAt q coefficient x t)
    (hinit : ∀ x, q x 0 = initialState x)
    (x t : ℝ) :
    q x t = initialDataSolution eigenbasis eigenvalues initialState x t := by
  rw [cauchySolution coefficient eigenbasis eigenvalues heigen
    initialState q hq hpde hinit x t]
  exact (initialDataSolution_formula eigenbasis eigenvalues
    initialState x t).symm

/-- A classical whole-line Cauchy solution from periodic initial data obeys
the periodic boundary condition on the chosen spatial interval. -/
theorem periodicCauchy_boundary
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (eigenbasis p) =
      eigenvalues p • eigenbasis p)
    (initialState : ℝ → (Fin m → ℝ)) (a b : ℝ)
    (hperiodic : IsPeriodicInitialState initialState (b - a))
    (q : ℝ → ℝ → (Fin m → ℝ))
    (hq : Differentiable ℝ (Function.uncurry q))
    (hpde : ∀ x t, IsConstantCoefficientLinearSystemSolutionAt q coefficient x t)
    (hinit : ∀ x, q x 0 = initialState x) :
    IsPeriodicBoundary q a b := by
  intro t ht
  rw [periodicCauchy_unique coefficient eigenbasis eigenvalues
    heigen initialState q hq hpde hinit a t,
    periodicCauchy_unique coefficient eigenbasis eigenvalues
      heigen initialState q hq hpde hinit b t]
  exact initialDataSolution_periodicBoundary
    eigenbasis eigenvalues initialState a b hperiodic t ht

/-- Periodic differentiable initial characteristic data construct a classical
whole-line Cauchy solution satisfying the source's endpoint condition.
The construction uses the existing m-family reconstruction theorem. -/
theorem periodicCauchyConstruction
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (eigenvalues : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (eigenbasis p) =
      eigenvalues p • eigenbasis p)
    (initialState : ℝ → (Fin m → ℝ))
    (hdiff : ∀ p, Differentiable ℝ
      (fun x => initialCharacteristicVariables eigenbasis initialState x p))
    (a b : ℝ)
    (hperiodic : IsPeriodicInitialState initialState (b - a)) :
    (∀ x t, IsConstantCoefficientLinearSystemSolutionAt
      (initialDataSolution eigenbasis eigenvalues initialState)
      coefficient x t) ∧
    (∀ x, initialDataSolution eigenbasis eigenvalues initialState x 0 =
      initialState x) ∧
    IsPeriodicBoundary
      (initialDataSolution eigenbasis eigenvalues initialState) a b := by
  let w : ℝ → ℝ → Fin m → ℝ := fun x t p =>
    travelingWave
      (fun y => initialCharacteristicVariables eigenbasis initialState y p)
      (eigenvalues p) x t
  have hw : ∀ p x t, IsLinearAdvectionSolutionAt
      (fun y s => w y s p) (eigenvalues p) x t := by
    intro p x t
    exact (travelingWave_isLinearAdvectionSolution (eigenvalues p) (hdiff p)) x t
  have hwi : ∀ x, w x 0 =
      initialCharacteristicVariables eigenbasis initialState x := by
    intro x
    funext p
    simp [w, travelingWave]
  have hsys := reconstructedCauchySolution coefficient eigenbasis
    eigenvalues heigen initialState w hw hwi
  refine ⟨?_, ?_, initialDataSolution_periodicBoundary
    eigenbasis eigenvalues initialState a b hperiodic⟩
  · intro x t
    change IsConstantCoefficientLinearSystemSolutionAt
      (fun ξ τ => ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec (w ξ τ))
      coefficient x t
    exact hsys.1 x t
  · intro x
    change ((Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis).mulVec (w x 0) =
      initialState x
    exact hsys.2 x


end NumStability
