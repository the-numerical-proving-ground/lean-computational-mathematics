/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.MaxwellPlaneWaveMatrixModel

/-!
# Maxwell Plane Wave Matrix Target
-/

namespace NumStability.ConservationLaws

/-- The printed matrix has the stated four entries and acts on the spatial
derivative of the ordered state `(E²,B³)` as required by. -/
def maxwellPlaneWaveMatrixTarget : Prop :=
  ∀ (permittivity permeability : ℝ),
    permittivity ≠ 0 → permeability ≠ 0 →
    (maxwellPlaneWaveCoefficient permittivity permeability =
        !![0, 1 / (permittivity * permeability); 1, 0] ∧
      (∀ spatialDerivative : Fin 2 → ℝ,
        (maxwellPlaneWaveCoefficient permittivity permeability).mulVec spatialDerivative =
          ![(1 / (permittivity * permeability)) * spatialDerivative 1,
            spatialDerivative 0]))

end NumStability.ConservationLaws
