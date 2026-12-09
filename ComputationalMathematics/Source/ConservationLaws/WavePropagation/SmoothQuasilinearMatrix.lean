/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.QuasilinearMatrix
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.SmoothQuasilinearMatrixTarget

/-!
# The smooth positive-dimensional Jacobian form of a conservation law
-/

namespace NumStability.ConservationLaws

/-- The chain rule gives throughout a smooth state. -/
theorem smoothQuasilinearMatrix : smoothQuasilinearMatrixTarget := by
  intro m _hm q flux derivative _hq x t qx hqx hflux
  exact quasilinearMatrix m q flux derivative x t qx hqx hflux

end NumStability.ConservationLaws
