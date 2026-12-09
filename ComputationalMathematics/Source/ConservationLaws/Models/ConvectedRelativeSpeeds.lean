/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.ConvectedRelativeSpeedsTarget
import ComputationalMathematics.Source.ConservationLaws.Acoustics.ConvectedAcousticsEigenvalues
import Mathlib.Tactic

/-!
# ConvectedRelativeSpeeds

Proof of observer-relative acoustic characteristic speeds.
-/

namespace NumStability.ConservationLaws

theorem convectedRelativeSpeeds : convectedRelativeSpeedsTarget := by
  intro bulkModulus density backgroundVelocity hbulk hdensity
  obtain ⟨hleft, hright⟩ := convectedAcousticsEigenvalues
    bulkModulus density backgroundVelocity hbulk hdensity
  exact ⟨hleft, hright, by ring, by ring⟩


end NumStability.ConservationLaws
