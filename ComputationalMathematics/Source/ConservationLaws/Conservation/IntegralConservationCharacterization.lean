/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.IntegralConservation

/-!
# Integral Conservation Characterization



integrability. Its use at discontinuities requires a separate interpretation audit.
-/

open MeasureTheory

namespace NumStability

/-- The classical rate formulation of the relation, including every oriented
interval and explicit Bochner integrability. This is a correspondence theorem,
not a claim that discontinuous fields have a classical rate at every time. -/
theorem integralConservation_iff
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ)) :
    integralConservation q flux ↔
      ∀ x₁ x₂ t,
        IntervalIntegrable (fun x => q x t) volume x₁ x₂ ∧
          HasDerivAt (fun τ => ∫ x in x₁..x₂, q x τ)
            (flux (q x₁ t) - flux (q x₂ t)) t :=
  Iff.rfl

end NumStability
