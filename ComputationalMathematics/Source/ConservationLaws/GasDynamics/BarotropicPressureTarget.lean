/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.GasDynamics.BarotropicPressureModel

/-!
# Density-only equation of state

 evaluates the prescribed pressure law at the actual density.
The derivative-sign requirement of the relation is a separate model assumption.
-/

namespace NumStability.ConservationLaws

/-- Pressure in the chosen density-only model is the pressure law at density. -/
def barotropicPressureTarget : Prop :=
  ∀ (pressureLaw : ℝ → ℝ) (density : ℝ → ℝ → ℝ) (x t : ℝ),
    barotropicPressure pressureLaw density x t = pressureLaw (density x t)

end NumStability.ConservationLaws
