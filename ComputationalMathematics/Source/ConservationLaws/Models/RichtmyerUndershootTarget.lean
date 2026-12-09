/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.RichtmyerPredictor

/-!
# A scalar step-data application of the Richtmyer method

This separately specified supporting application uses the actual numerical
method in the equations,, and the relation. It does not quantify the word
"often" in the oscillation remark or assert a nonlinear-system result.
-/

namespace NumStability

/-- Unit step grid values with the jump to the right of cell zero. -/
def richtmyerUnitStepData (j : ℤ) : ℝ :=
  if 0 < j then 1 else 0

/-- Cell zero after one actual Richtmyer step for scalar flux `speed * state`. -/
noncomputable def richtmyerUnitStepAtOrigin
    (speed timeStep cellWidth : ℝ) : ℝ :=
  finiteVolumeUpdate timeStep cellWidth
    (fun (j : ℤ) (_ : Fin 1) => richtmyerUnitStepData j)
    (localInterfaceFlux
      (richtmyerFlux timeStep cellWidth
        (fun (state : Fin 1 → ℝ) (_ : Fin 1) => speed * state 0))
      (fun (j : ℤ) (_ : Fin 1) => richtmyerUnitStepData j)) 0 0

/-- The specified unit step is nonnegative, while every positive subunit
Courant choice produces the stated strict undershoot in its first update.
This is a supporting application, not a characterization of spurious oscillation.
-/
def RichtmyerUnitStepUndershootTarget : Prop :=
  (∀ j : ℤ, 0 ≤ richtmyerUnitStepData j ∧
    richtmyerUnitStepData j ≤ 1) ∧
  ∀ speed timeStep cellWidth : ℝ,
    0 < speed → 0 < timeStep → 0 < cellWidth →
      speed * timeStep / cellWidth < 1 →
        richtmyerUnitStepAtOrigin speed timeStep cellWidth =
            (speed * timeStep / cellWidth) *
              (speed * timeStep / cellWidth - 1) / 2 ∧
          richtmyerUnitStepAtOrigin speed timeStep cellWidth < 0

end NumStability
