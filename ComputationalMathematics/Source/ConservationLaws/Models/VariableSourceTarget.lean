/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.ConservationLaw

/-!
# Variable linear source term

Proof-free statement of the product-rule rewrite of. Matrix
derivatives are specified entrywise and the state derivative is the actual
spatial derivative at the point.
-/

namespace NumStability.ConservationLaws

/-- For differentiable `A(x)` and `q(x,t)`, the conservative residual
`qₜ + ∂ₓ(A(x)q) = 0` is equivalent to
`qₜ + A(x)qₓ = -A'(x)q`. -/
def variableSourceTarget : Prop :=
  ∀ {ι : Type*} [Fintype ι]
      (coefficient : ℝ → Matrix ι ι ℝ)
      (q : ℝ → ℝ → (ι → ℝ)) (x t : ℝ)
      (coefficientDerivative : Matrix ι ι ℝ) (spaceDerivative : ι → ℝ),
    (∀ i j, HasDerivAt (fun ξ => coefficient ξ i j)
      (coefficientDerivative i j) x) →
    HasDerivAt (fun ξ => q ξ t) spaceDerivative x →
      ((∃ timeDerivative fluxDerivative : ι → ℝ,
        HasDerivAt (fun τ => q x τ) timeDerivative t ∧
          HasDerivAt (fun ξ => (coefficient ξ).mulVec (q ξ t))
            fluxDerivative x ∧
            timeDerivative + fluxDerivative = 0) ↔
        (∃ timeDerivative : ι → ℝ,
          HasDerivAt (fun τ => q x τ) timeDerivative t ∧
            timeDerivative + (coefficient x).mulVec spaceDerivative =
              -(coefficientDerivative.mulVec (q x t))))

end NumStability.ConservationLaws
