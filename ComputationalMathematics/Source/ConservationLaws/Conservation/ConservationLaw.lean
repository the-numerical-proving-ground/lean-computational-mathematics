/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.ConservationLaw

/-!
# Conservation Law



-/

namespace NumStability

/-- the pointwise classical conservation law
`q_t(x,t) + f(q(x,t))_x = 0`. -/
abbrev conservationLawAt
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ)) (x t : ℝ) : Prop :=
  IsConservationLawSolutionAt q flux x t

/-- expanded into its time, flux-space, and zero-residual
clauses. -/
theorem conservationLawAt_iff
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ)) (x t : ℝ) :
    conservationLawAt q flux x t ↔
      ∃ qt fluxx : Fin m → ℝ,
        HasDerivAt (fun τ => q x τ) qt t ∧
          HasDerivAt (fun ξ => flux (q ξ t)) fluxx x ∧
            qt + fluxx = 0 :=
  Iff.rfl

end NumStability
