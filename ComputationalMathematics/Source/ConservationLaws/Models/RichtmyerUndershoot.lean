/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.RichtmyerUndershootTarget
import Mathlib.Tactic.NormNum

/-!
# A strict undershoot in the actual Richtmyer update

The initial unit step lies in `[0, 1]`, whereas cell zero becomes strictly
negative for every positive subunit Courant number. This proves the selected
scalar supporting application, with the original numerical method unchanged.
-/

namespace NumStability

/-- The reviewed scalar unit-step application of the equations,,
and the relation, for every positive subunit Courant choice. -/
theorem richtmyerUnitStepUndershoot :
    RichtmyerUnitStepUndershootTarget := by
  constructor
  · intro j
    by_cases hj : 0 < j <;> simp [richtmyerUnitStepData, hj]
  · intro speed timeStep cellWidth hspeed htime hwidth hcfl
    have hvalue : richtmyerUnitStepAtOrigin speed timeStep cellWidth =
        (speed * timeStep / cellWidth) * (speed * timeStep / cellWidth - 1) / 2 := by
      simp [richtmyerUnitStepAtOrigin, finiteVolumeUpdate,
        conservativeFluxDifferenceUpdateInt, localInterfaceFlux,
        richtmyerFlux, richtmyerPredictor,
        richtmyerUnitStepData, div_eq_mul_inv, mul_inv_rev]
      ring
    refine ⟨hvalue, ?_⟩
    rw [hvalue]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (div_pos (mul_pos hspeed htime) hwidth) (sub_neg.mpr hcfl))
      (by norm_num)

end NumStability
