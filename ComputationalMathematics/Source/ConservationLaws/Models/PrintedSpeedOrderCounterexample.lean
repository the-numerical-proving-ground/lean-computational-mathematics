/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Models.PrintedSpeedOrderCounterexampleTarget
import ComputationalMathematics.Source.ConservationLaws.Elasticity.ElasticSpeedOrderCondition
import Mathlib.Tactic

/-!
# Counterexample to unconditional P/S speed order
-/

namespace NumStability.ConservationLaws

/-- the statement displayed positive material conditions permit a slower P-wave. -/
theorem printedSpeedOrderCounterexample : printedSpeedOrderCounterexampleTarget := by
  dsimp [printedSpeedOrderCounterexampleTarget,
    compressionalWaveSpeed, shearWaveSpeed]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hspeed : Real.sqrt (1 / 2 : ℝ) < Real.sqrt 1 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  convert hspeed using 1 <;> norm_num

end NumStability.ConservationLaws
