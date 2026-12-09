/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.LinearAcoustics

/-!
# Linear Acoustics Characterization



-/

namespace NumStability

/-- Classical equation-form correspondence for the two acoustic equations,
on independently supplied fields and a nonzero density. -/
theorem linearAcousticsAt_iff
    (pressure velocity : ℝ → ℝ → ℝ)
    (bulkModulus density x t : ℝ) (_hdensity : density ≠ 0) :
    linearAcousticsAt pressure velocity bulkModulus density x t ↔
      ∃ pt px ut ux : ℝ,
        HasDerivAt (fun τ => pressure x τ) pt t ∧
          HasDerivAt (fun ξ => pressure ξ t) px x ∧
            HasDerivAt (fun τ => velocity x τ) ut t ∧
              HasDerivAt (fun ξ => velocity ξ t) ux x ∧
                pt + bulkModulus * ux = 0 ∧ ut + density⁻¹ * px = 0 :=
  Iff.rfl

end NumStability
