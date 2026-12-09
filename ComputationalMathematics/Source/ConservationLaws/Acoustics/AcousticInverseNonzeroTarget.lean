/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAcoustics

/-!
# AcousticInverseNonzeroTarget

Target for the acoustic eigenvector-matrix inverse under nonzero impedance.
-/

namespace NumStability.ConservationLaws

/-- Acoustic eigenvector-matrix inverse under nonzero impedance. -/
def acousticInverseNonzeroTarget : Prop :=
  ∀ (density soundSpeed : ℝ),
    acousticImpedance density soundSpeed ≠ 0 →
      (linearAcousticsEigenvectorMatrix density soundSpeed)⁻¹ =
        linearAcousticsEigenvectorMatrixInverse density soundSpeed


end NumStability.ConservationLaws
