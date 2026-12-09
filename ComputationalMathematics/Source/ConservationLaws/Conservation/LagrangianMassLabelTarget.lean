/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.LagrangianMassLabelModel

/-!
# Lagrangian Mass Label Target
-/

open MeasureTheory

namespace NumStability.ConservationLaws

/-- The initial particle label is the oriented integral of initial density
from the reference point to that particle's initial physical location. -/
def lagrangianMassLabelTarget : Prop :=
  ∀ (initialDensity : ℝ → ℝ) (referenceLocation x : ℝ),
    IntervalIntegrable initialDensity volume referenceLocation x →
      lagrangianMassLabel initialDensity referenceLocation x =
        ∫ s in referenceLocation..x, initialDensity s

end NumStability.ConservationLaws
