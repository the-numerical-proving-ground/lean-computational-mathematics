/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.TracerFluxModel

/-!
# Tracer State Flux Target

The state argument is linear tracer density, distinct from position and time.
Velocity is prescribed. The scalar output is signed rightward tracer mass per
time, as documented by `stateFlux` in the one-dimensional dilute-tracer model.
-/

namespace NumStability.ConservationLaws

/-- The flux function with explicit density-state, position, and time inputs. -/
def stateFluxTarget : Prop :=
  ∀ (velocity : ℝ → ℝ → ℝ) (state x t : ℝ),
    0 ≤ state → stateFlux velocity state x t = velocity x t * state

end NumStability.ConservationLaws
