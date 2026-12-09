/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.FiniteVolume.RiemannData

/-!
# Riemann Initial Data



specifies `q_l` for `x < 0` and `q_r` for `x > 0`; it does not choose a value at
the jump point `x = 0`.
-/

namespace NumStability

/--  as a predicate on an `m`-component initial state. There is
intentionally no condition at `x = 0`. -/
abbrev riemannInitialDataRiemannData {m : ℕ}
    (initialState : ℝ → (Fin m → ℝ))
    (leftState rightState : Fin m → ℝ) : Prop :=
  IsRiemannData initialState leftState rightState

/-- For every freely chosen value at the origin, the parameterized initial
state has the two branches in the equation, and takes precisely that
chosen value at `x = 0`. -/
theorem riemannInitialData_piecewise_constant {m : ℕ}
    (leftState valueAtOrigin rightState : Fin m → ℝ) :
    riemannInitialDataRiemannData
        (riemannData leftState valueAtOrigin rightState)
        leftState rightState ∧
      riemannData leftState valueAtOrigin rightState 0 = valueAtOrigin := by
  exact ⟨riemannData_isRiemannData leftState valueAtOrigin rightState,
    riemannData_zero leftState valueAtOrigin rightState⟩

/--  permits exactly one free datum: the value at the origin. -/
theorem riemannInitialDataCharacterization {m : ℕ}
    (initialState : ℝ → (Fin m → ℝ))
    (leftState rightState : Fin m → ℝ) :
    riemannInitialDataRiemannData initialState leftState rightState ↔
      ∃ valueAtOrigin,
        initialState = riemannData leftState valueAtOrigin rightState :=
  isRiemannData_iff_exists_valueAtOrigin initialState leftState rightState

end NumStability
