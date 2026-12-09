/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAcoustics

/-!
# Explicit acoustic eigenvector matrix
-/

namespace NumStability.ConservationLaws

/-- the acoustic eigenvector matrix written in terms of the
acoustic impedance. -/
def acousticEigenvectorMatrixFormulaTarget : Prop :=
  ∀ (density soundSpeed : ℝ),
    linearAcousticsEigenvectorMatrix density soundSpeed =
      !![-acousticImpedance density soundSpeed,
          acousticImpedance density soundSpeed; 1, 1]

end NumStability.ConservationLaws
