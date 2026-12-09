/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.TimeStepping.PredictorCorrectorFluxTargets
import ComputationalMathematics.Source.ConservationLaws.Conservation.ForwardFluxBalance
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersPhysicalFluctuations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Corrector Physical Flux

The right-going fluctuations are the computed Burgers fan/shock contributions
or actual scalar and eigenbasis waves. Their subtraction from the original
right physical flux gives the selected interface flux and its time average.
-/

namespace NumStability

private theorem correctorPhysicalFluxPhysical_burgers : BurgersCorrectorPhysicalFluxTarget := by
  intro left right
  have hfan := (burgersFanShockContribution_eq_physical left right).2
  have hrule : burgersPhysicalPlusFluctuation left right =
      (if left < 0 ∧ 0 < right then right ^ 2 / 2
       else max 0 ((left + right) / 2) * (right - left)) := by
    simpa only [apply_ite] using
      congrArg Prod.snd (burgersPhysicalFluctuations_entropy_rule left right)
  have h37 := forwardFluxBalance.1 left right
  refine ⟨hfan, hrule, ?_, h37.2.2.2.1, ?_⟩
  · intro time htime
    refine ⟨(h37.2.2.1 time htime).2, ?_⟩
    rw [hfan, burgersPhysicalPlusFluctuation]
    ring
  · intro horder hstationary representative hrep
    have h := burgersPhysicalFluctuations_stationary
      left right horder hstationary representative hrep
    exact ⟨h.1, hfan.trans h.2.2⟩

private theorem correctorPhysicalFluxPhysical_scalarAffine :
    AffineCorrectorPhysicalFluxTarget := by
  intro a b left right representative _hrep
  dsimp only
  have hflux : (if a < 0 then a * right + b else a * left + b) =
      a * right + b - max a 0 * (right - left) := by
    by_cases ha : a < 0
    · rw [ite_eq_left ha, max_eq_right ha.le]
      ring
    · rw [ite_eq_right ha, max_eq_left (le_of_not_gt ha)]
      ring
  refine ⟨?_, hflux, ?_, ?_⟩
  · intro time htime
    simpa only [smul_eq_mul] using
      travelingRiemann_affineFlux_zeroRay a b left representative right htime
  · rw [hflux]
    ring
  · intro duration hduration
    exact scalarAffineRiemann_flux_timeAverage a b left representative right hduration

private theorem correctorPhysicalFluxPhysical_linear : LinearCorrectorPhysicalFluxTarget := by
  intro m hm coefficient basis speeds heigen left right representative hrep
  dsimp only
  have h37 := forwardFluxBalance.2.2 m hm coefficient basis speeds heigen
    left right representative hrep
  have hright := linearRiemannRightTraceFlux coefficient basis speeds
    heigen left right
  have hrightCommon := (forwardFluxBalance.2.2 m hm coefficient basis speeds
    heigen left right right (Or.inr rfl)).2.2.2.1 1 zero_lt_one
  have hflux : linearGodunovFlux coefficient basis speeds left right =
      coefficient.mulVec right - waveFluctuationsPositiveFluctuation speeds
        (riemannWave basis left right) := by
    simpa only [waveFluctuationsPositiveFluctuation] using hrightCommon.2.1.symm.trans hright
  refine ⟨?_, hflux, ?_, spectralFluctuations basis speeds left right, h37.2.2.2.2⟩
  · intro time htime
    exact (h37.2.2.2.1 time htime).2.1
  · rw [hflux]
    abel

/-- The complete selected, including actual positive
fluctuations, physical traces and every positive-duration average in all three
prescribed model applications. -/
theorem correctorPhysicalFluxPhysical : CorrectorPhysicalFluxSpecification :=
  ⟨correctorPhysicalFluxPhysical_burgers, correctorPhysicalFluxPhysical_scalarAffine,
    correctorPhysicalFluxPhysical_linear⟩

end NumStability
