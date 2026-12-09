/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.WavePropagation.UpwindWavePropagation

/-!
# Signed characteristic speeds

Each wave speed uses the same positive and negative part operation already
introduced for scalar upwinding in the relation.
-/

namespace NumStability

/-- applied to each wave family without introducing a
second pair of speed-part definitions. -/
theorem waveSpeedParts
    {m : ℕ} (waveSpeed : Fin m → ℝ) :
    ∀ p, positiveVelocity (waveSpeed p) = max (waveSpeed p) 0 ∧
      negativeVelocity (waveSpeed p) = min (waveSpeed p) 0 := by
  intro p
  exact positive_and_negative_velocity_eq_max_min (waveSpeed p)

/-- The difference of the positive and negative speed parts is the absolute
speed, as used in the wave-propagation reformulation. -/
theorem positiveVelocity_sub_negativeVelocity (velocity : ℝ) :
    positiveVelocity velocity - negativeVelocity velocity = |velocity| := by
  simpa only [positiveVelocity, negativeVelocity, zero_sub, abs_neg] using
    (max_sub_min_eq_abs velocity (0 : ℝ))

end NumStability
