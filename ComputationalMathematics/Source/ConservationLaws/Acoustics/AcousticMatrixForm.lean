/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ConstantLinearSystem
import ComputationalMathematics.Source.ConservationLaws.Acoustics.LinearAcoustics

/-!
# Acoustic Matrix Form



-/

namespace NumStability

/-- the pressure--velocity are exactly the
constant-coefficient system with state `(p,u)` and matrix
`[[0,K],[1/ρ,0]]`. -/
theorem acousticsMatrixForm
    (pressure velocity : ℝ → ℝ → ℝ)
    (bulkModulus density x t : ℝ) (_hdensity : density ≠ 0) :
    constantLinearSystemAt
        (linearAcousticsState pressure velocity)
        (linearAcousticsMatrix bulkModulus density) x t ↔
      linearAcousticsAt
        pressure velocity bulkModulus density x t :=
  linearAcoustics_matrixForm_iff
    pressure velocity bulkModulus density x t

end NumStability
