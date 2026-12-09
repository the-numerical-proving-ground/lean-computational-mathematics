/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.IntegralConservationLaw
import ComputationalMathematics.Source.ConservationLaws.Conservation.ConservationLaw
import ComputationalMathematics.Source.ConservationLaws.Conservation.IntegralConservation

/-!
# Smooth integral-to-differential implication



-/

open MeasureTheory
open scoped Interval

namespace NumStability

/-- Sufficient classical smoothness and differentiation under the integral
turn into the pointwise. -/
theorem integralLaw_impliesDifferentialLaw_of_smooth
    {m : ℕ} (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ))
    (qt fluxx : ℝ → (Fin m → ℝ)) (t : ℝ)
    (hintegralLaw : integralConservation q flux)
    (hqt : ∀ x, HasDerivAt (fun τ => q x τ) (qt x) t)
    (hfluxx : ∀ x,
      HasDerivAt (fun ξ => flux (q ξ t)) (fluxx x) x)
    (hqtIntegrable : ∀ a b, IntervalIntegrable qt volume a b)
    (hfluxxIntegrable : ∀ a b, IntervalIntegrable fluxx volume a b)
    (hinterchange : ∀ a b,
      HasDerivAt (fun τ => ∫ x in a..b, q x τ)
        (∫ x in a..b, qt x) t)
    (hresidualContinuous : Continuous fun x => qt x + fluxx x) :
    ∀ x, conservationLawAt q flux x t :=
  integralConservationLaw_implies_pointwise
    q flux qt fluxx t hintegralLaw hqt hfluxx hqtIntegrable
      hfluxxIntegrable hinterchange hresidualContinuous

end NumStability
