/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticsEigenvalues
import ComputationalMathematics.Source.ConservationLaws.Models.SoundSpeedFormulaTarget

/-!
# Acoustic sound-speed formula
-/

namespace NumStability.ConservationLaws

/-- reusing the already integrated acoustic-speed
producer for the acoustic system. -/
theorem soundSpeedFormula : soundSpeedFormulaTarget := by
  intro bulkModulus density hbulkModulus hdensity
  have hacoustics :=
    NumStability.acousticsMatrixEigenvalues hbulkModulus hdensity
  exact ⟨Real.sqrt (bulkModulus / density), rfl, hacoustics.1⟩

end NumStability.ConservationLaws
