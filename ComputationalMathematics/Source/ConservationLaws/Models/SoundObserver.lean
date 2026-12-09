/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Tactic.Ring
import ComputationalMathematics.Source.ConservationLaws.Models.SoundObserverTarget

/-!
# Sound speeds relative to the fluid and to a fixed observer
-/

namespace NumStability.ConservationLaws

/-- The observer interpretation: the common
background velocity cancels when fixed-observer wave velocities are measured
relative to the fluid. -/
theorem soundObserver : soundObserverTarget := by
  intro soundSpeed backgroundVelocity
  constructor <;> ring

end NumStability.ConservationLaws
