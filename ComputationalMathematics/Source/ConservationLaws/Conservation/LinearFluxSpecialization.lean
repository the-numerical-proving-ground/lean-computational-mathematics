/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ConstantLinearSystem
import ComputationalMathematics.Source.ConservationLaws.Conservation.ConservationLaw

/-!
# Constant linear flux specialization



conservation law with the linear flux `f(q) = A q`.
-/

namespace NumStability

/-- Every pointwise solution of is a solution of equation
The stated relation with the linear flux `f(q) = A q`. -/
theorem isLinearFluxConservationLaw
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (coefficient : Matrix (Fin m) (Fin m) ℝ) (x t : ℝ)
    (hsystem : constantLinearSystemAt
      q coefficient x t) :
    conservationLawAt q
      (constantLinearFlux coefficient) x t :=
  constantCoefficientLinearSystem_isConservationLaw
    q coefficient x t hsystem

/-- If the state itself has a spatial derivative, with
`f(q) = A q` and are equivalent pointwise. -/
theorem linearFlux_gives_linear_advection
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (coefficient : Matrix (Fin m) (Fin m) ℝ) (x t : ℝ)
    (qx : Fin m → ℝ)
    (hqx : HasDerivAt (fun ξ => q ξ t) qx x) :
    conservationLawAt q
        (constantLinearFlux coefficient) x t ↔
      constantLinearSystemAt q coefficient x t :=
  conservationLaw_constantLinearFlux_iff
    q coefficient x t qx hqx

end NumStability
