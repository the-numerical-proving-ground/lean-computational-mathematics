/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticEigenvectorMatrixTarget

/-!
# Ordered acoustic eigenvector matrix
-/

namespace NumStability.ConservationLaws

/-- the explicit matrix has the left-going acoustic
eigenvector as its first column and the right-going eigenvector as its second. -/
theorem acousticEigenvectorMatrix : acousticEigenvectorMatrixTarget := by
  intro density soundSpeed
  constructor
  · funext i
    fin_cases i <;>
      simp [linearAcousticsEigenvectorMatrix, linearAcousticsLeftEigenvector]
  · funext i
    fin_cases i <;>
      simp [linearAcousticsEigenvectorMatrix, linearAcousticsRightEigenvector]

end NumStability.ConservationLaws
