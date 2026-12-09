/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.ConstantCoefficientLinearSystem

/-!
# Constant Linear System



-/

namespace NumStability

/-- a real `m`-component field satisfies
`q_t + A q_x = 0` at `(x, t)` for a constant real `m`-by-`m` matrix `A`. -/
abbrev constantLinearSystemAt
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (coefficient : Matrix (Fin m) (Fin m) ℝ) (x t : ℝ) : Prop :=
  IsConstantCoefficientLinearSystemSolutionAt q coefficient x t

/-- The pointwise predicate for the equation, expanded into its time
derivative, space derivative, and zero-residual clauses. -/
theorem constantLinearSystemAt_iff
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (coefficient : Matrix (Fin m) (Fin m) ℝ) (x t : ℝ) :
    constantLinearSystemAt q coefficient x t ↔
      ∃ qt qx : Fin m → ℝ,
        HasDerivAt (fun τ => q x τ) qt t ∧
          HasDerivAt (fun ξ => q ξ t) qx x ∧
            qt + coefficient.mulVec qx = 0 :=
  Iff.rfl

/-- every proof-carrying constant-coefficient system asserts
the displayed PDE globally on `ℝ × ℝ`. This theorem is deliberately not a
definitional `P ↔ P`: its conclusion is the equation required of the system's
unknown state. -/
theorem constantLinearSystem
    {m : ℕ} {coefficient : Matrix (Fin m) (Fin m) ℝ}
    (system : ConstantCoefficientLinearSystemSolution coefficient) :
    ∀ x t, ∃ qt qx : Fin m → ℝ,
      HasDerivAt (fun τ => system.state x τ) qt t ∧
        HasDerivAt (fun ξ => system.state ξ t) qx x ∧
          qt + coefficient.mulVec qx = 0 := by
  intro x t
  exact system.satisfies x t

end NumStability
