/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticEigenvectorMatrixFormulaTarget

/-!
# Explicit acoustic eigenvector matrix
-/

namespace NumStability.ConservationLaws

/-- the acoustic eigenvector matrix in terms of impedance. -/
theorem acousticEigenvectorMatrixFormula : acousticEigenvectorMatrixFormulaTarget := by
  intro density soundSpeed
  simp [linearAcousticsEigenvectorMatrix, acousticImpedance]

end NumStability.ConservationLaws
