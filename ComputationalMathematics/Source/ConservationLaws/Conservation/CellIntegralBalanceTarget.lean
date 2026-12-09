/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.IntegralConservationLaw
import ComputationalMathematics.Source.ConservationLaws.Models.Cell

/-!
# Cell Integral Balance Target

The source specializes the integral conservation law to an ordered grid cell.
The result is on and uses the open cell defined on.
-/

open MeasureTheory

namespace NumStability

/-- Proposed proof-free statement for the cellwise integral balance in the relation. -/
def cellIntegralBalanceTarget
    {m : ℕ} (interface : ℤ → ℝ)
    (q : ℝ → ℝ → (Fin m → ℝ))
    (flux : (Fin m → ℝ) → (Fin m → ℝ))
    (i : ℤ) (t : ℝ) : Prop :=
  interface (i - 1) < interface i →
    IsIntegralConservationLawSolution q flux →
      HasDerivAt (fun τ => ∫ x in finiteVolumeCell interface i, q x τ)
        (flux (q (interface (i - 1)) t) - flux (q (interface i) t)) t

end NumStability
