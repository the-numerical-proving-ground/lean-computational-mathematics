/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.FluidModels.SignedSourceDensityTarget

/-!
# The signed source-density definition

This wrapper records the local `(q,x,t)` dependence and the convention that a
negative source-density value denotes a sink.
-/

namespace NumStability.ConservationLaws

/-- The signed local source-density model has the evaluation and sink semantics
specified in. -/
theorem signedSourceDensityDefinition : signedSourceDensityTarget := by
  intro sourceDensity state position time hnegative
  exact hnegative

end NumStability.ConservationLaws
