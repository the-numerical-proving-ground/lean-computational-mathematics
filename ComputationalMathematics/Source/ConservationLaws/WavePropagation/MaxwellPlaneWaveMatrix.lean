/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.MaxwellPlaneWaveMatrixTarget
import Mathlib.Tactic

/-!
# Transverse Maxwell coefficient matrix
-/

namespace NumStability.ConservationLaws

/-- The printed matrix and its action on the ordered electric/magnetic state. -/
theorem maxwellPlaneWaveMatrix : maxwellPlaneWaveMatrixTarget := by
  intro ε μ hε hμ
  constructor
  · rfl
  · intro spatialDerivative
    funext component
    fin_cases component <;>
      simp [maxwellPlaneWaveCoefficient, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]

end NumStability.ConservationLaws
