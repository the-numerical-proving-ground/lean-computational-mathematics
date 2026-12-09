/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.ConservationLaw

/-!
# Quasilinear Form



-/

namespace NumStability

/-- the pointwise quasilinear residual
`q_t + f'(q) q_x = 0`. -/
abbrev quasilinearAt
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (fluxDerivative :
      (Fin m → ℝ) → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (x t : ℝ) : Prop :=
  IsQuasilinearConservationLawSolutionAt q fluxDerivative x t

/-- The spatial chain rule rewrites as, under
explicit derivatives of the state slice and the flux at the current state. -/
theorem quasilinearForm
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ))
    (fluxDerivative :
      (Fin m → ℝ) → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)))
    (x t : ℝ) (qx : Fin m → ℝ)
    (hqx : HasDerivAt (fun ξ => q ξ t) qx x)
    (hflux : HasFDerivAt flux (fluxDerivative (q x t)) (q x t)) :
    conservationLawAt q flux x t ↔
      quasilinearAt q fluxDerivative x t :=
  conservationLaw_iff_quasilinearAt
    q flux fluxDerivative x t qx hqx hflux

end NumStability
