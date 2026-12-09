/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticMatrixForm
import ComputationalMathematics.Source.ConservationLaws.Conservation.ConservationLaw

/-!
# Algebraic conservation form of linear acoustics



conservation form.  The nearby statement that pressure and velocity are only
approximately physical conserved quantities is an empirical modeling caveat,
not a theorem of this formal system.
-/

namespace NumStability

/-- Every pointwise solution of the linear-acoustics equations is a
conservation-law solution with flux `q ↦ A q` for the acoustics matrix. -/
theorem acoustics_hasConservationForm
    (pressure velocity : ℝ → ℝ → ℝ)
    (bulkModulus density x t : ℝ) (hdensity : density ≠ 0)
    (hacoustics : linearAcousticsAt
      pressure velocity bulkModulus density x t) :
    conservationLawAt
      (linearAcousticsState pressure velocity)
      (constantLinearFlux (linearAcousticsMatrix bulkModulus density)) x t := by
  apply constantCoefficientLinearSystem_isConservationLaw
  exact (acousticsMatrixForm
    pressure velocity bulkModulus density x t hdensity).2 hacoustics

end NumStability
