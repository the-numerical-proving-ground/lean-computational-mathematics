/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.IntegralConservationLaw

/-!
# Integral Conservation



-/

open MeasureTheory
open scoped Interval

namespace NumStability

/-- with Bochner integrability recorded explicitly. -/
abbrev integralConservation
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  IsIntegralConservationLawSolution q flux

/-- An integral-law solution has the printed endpoint-flux derivative on
every oriented interval. -/
theorem fluxBalance
    {m : ℕ} {q : ℝ → ℝ → (Fin m → ℝ)}
    {flux : (Fin m → ℝ) → (Fin m → ℝ)}
    (hsolution : integralConservation q flux)
    (x₁ x₂ t : ℝ) :
    IntervalIntegrable (fun x => q x t) volume x₁ x₂ ∧
      HasDerivAt (fun τ => ∫ x in x₁..x₂, q x τ)
        (flux (q x₁ t) - flux (q x₂ t)) t :=
  hsolution x₁ x₂ t

end NumStability
