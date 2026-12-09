/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.PredictorCorrectorFluxTargets
import ComputationalMathematics.Source.ConservationLaws.Conservation.ForwardFluxBalance
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersPhysicalFluctuations
import Mathlib.Tactic.Ring

/-!
# Predictor Physical Flux

The negative fluctuations are the computed Burgers fan/shock contributions or
the actual scalar and eigenbasis waves. The physical traces and their time
averages reuse the verified model constructions of.
-/

namespace NumStability

private theorem physical_burgers : BurgersPredictorPhysicalFluxTarget := by
  intro left right
  have hfan := (burgersFanShockContribution_eq_physical left right).1
  have hrule : burgersPhysicalMinusFluctuation left right =
      (if left < 0 ∧ 0 < right then -(left ^ 2) / 2
       else min 0 ((left + right) / 2) * (right - left)) := by
    simpa only [apply_ite] using
      congrArg Prod.fst (burgersPhysicalFluctuations_entropy_rule left right)
  have h37 := forwardFluxBalance.1 left right
  refine ⟨hfan, hrule, ?_, h37.2.2.2.1, ?_⟩
  · intro time htime
    refine ⟨(h37.2.2.1 time htime).2, ?_⟩
    rw [hfan, burgersPhysicalMinusFluctuation]
    ring
  · intro horder hstationary representative hrep
    have h := burgersPhysicalFluctuations_stationary
      left right horder hstationary representative hrep
    exact ⟨h.1, hfan.trans h.2.1⟩

private theorem physical_scalarAffine :
    AffinePredictorPhysicalFluxTarget := by
  intro a b left right representative _hrep
  dsimp only
  have hflux : (if a < 0 then a * right + b else a * left + b) =
      a * left + b + min a 0 * (right - left) := by
    by_cases ha : a < 0
    · rw [ite_eq_left ha, min_eq_left ha.le]
      ring
    · rw [ite_eq_right ha, min_eq_right (le_of_not_gt ha)]
      ring
  refine ⟨?_, hflux, ?_, ?_⟩
  · intro time htime
    simpa only [smul_eq_mul] using
      travelingRiemann_affineFlux_zeroRay a b left representative right htime
  · rw [hflux]
    ring
  · intro duration hduration
    exact scalarAffineRiemann_flux_timeAverage a b left representative right hduration

private theorem physical_linear : LinearPredictorPhysicalFluxTarget := by
  intro m hm coefficient basis speeds heigen left right representative hrep
  dsimp only
  have h37 := forwardFluxBalance.2.2 m hm coefficient basis speeds heigen
    left right representative hrep
  have hflux : linearGodunovFlux coefficient basis speeds left right =
      coefficient.mulVec left + waveFluctuationsNegativeFluctuation speeds
        (riemannWave basis left right) := by
    simpa only [waveFluctuationsNegativeFluctuation] using
      linearGodunovFlux_eq_left_flux_add_negative_waves coefficient basis speeds left right
  refine ⟨?_, hflux, ?_, negativeCoefficientPart_apply_jump_eq_negative_fluctuation basis speeds left right, h37.2.2.2.2⟩
  · intro time htime
    exact (h37.2.2.2.1 time htime).2.1
  · rw [hflux]
    exact add_sub_cancel_left _ _

/-- The complete selected: original left physical flux plus
the actual negative fluctuation, including interface traces and every positive
time average in the Burgers, scalar-affine and real-eigenbasis linear cases. -/
theorem predictorPhysicalFluxPhysical : PredictorPhysicalFluxSpecification :=
  ⟨physical_burgers, physical_scalarAffine,
    physical_linear⟩

end NumStability
