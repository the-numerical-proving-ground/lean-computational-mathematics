/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticPressureFromStressModel

/-!
# Acoustic Pressure Stress Identification Target
-/

namespace NumStability.ConservationLaws

/-- Pressure is negative normal stress at the same point, so positive
pressure perturbation corresponds to compressive negative stress. -/
def acousticPressureStressIdentificationTarget : Prop :=
  ∀ (normalStress : ℝ → ℝ → ℝ) (x t : ℝ),
    acousticPressureFromNormalStress normalStress x t = -normalStress x t ∧
      (0 < acousticPressureFromNormalStress normalStress x t ↔
        normalStress x t < 0)

end NumStability.ConservationLaws
