/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.PressureWaveFromAcoustics
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.PressureWaveTarget

/-!
# Acoustic pressure wave equation

The pressure-wave result supplies this restated equation under the
same explicit classical derivative assumptions.
-/

namespace NumStability.ConservationLaws

/-- The stationary acoustic solution satisfies the scalar pressure wave
equation. -/
theorem pressureWave : pressureWaveTarget := by
  intro bulkModulus density system hbulkModulus hdensity x t ptt pxx uxt utx
    hptt huxt hutx hpxx hmixed
  exact pressureWave_from_classical_acoustics system hbulkModulus hdensity
    x t ptt pxx uxt utx hptt huxt hutx hpxx hmixed

end NumStability.ConservationLaws
