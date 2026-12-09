/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Conservation.ForwardFluxBalanceTarget
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.BurgersPhysicalFluctuations
import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.LinearRiemannTraceFlux

/-!
# Forward Flux Balance

The actual Burgers shock/fan, scalar affine traveling step and complete-real-
eigenbasis linear field have the original physical interface flux and its exact
positive-duration time average. Initial data and forward rectangle conservation
are conclusions for those same fields. Stationary modes need not have a unique
state trace; their physical flux has the asserted common trace.
-/

open MeasureTheory Filter
open scoped Topology

namespace NumStability

private theorem forwardFluxBalance_of_rectangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → ℝ → E} {f : E → E}
    (hq : IsRectangleConservationLawSolution q f) :
    forwardRectangleFluxBalance q f := by
  exact ⟨fun time _ a b => hq.1 a b time,
    fun x s t _ _ => hq.2.1 x s t,
    fun a b s t _ _ => hq.2.2 a b s t⟩

private theorem forwardFluxBalanceBurgers : burgersForwardRectangleBalanceTarget := by
  intro left right
  have hq := burgersSelectedField_isRectangleSolution left right
  refine ⟨burgersSelectedField_initial left right,
    forwardFluxBalance_of_rectangle hq, ?_, ?_, ?_⟩
  · intro time htime
    have hstate := burgersSelectedField_interface left right time htime
    refine ⟨hstate, ?_⟩
    rw [hstate]
    rfl
  · intro duration hduration
    exact ⟨hq.2.1 0 0 duration,
      burgersPhysicalInterfaceFlux_timeAverage left right duration hduration⟩
  · intro horder hstationary representative hrep
    exact (burgersPhysicalFluctuations_stationary
      left right horder hstationary representative hrep).1

private theorem forwardFluxBalance_scalarAffine : affineForwardRectangleBalanceTarget := by
  intro a b left right representative _hrep
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp only [travelingWave_zero]
  · apply forwardFluxBalance_of_rectangle
    simpa only [smul_eq_mul] using
      travelingRiemann_isRectangleSolution_affineFlux a b left representative right
  · intro time htime
    have hv := travelingRiemann_affineFlux_zeroRay a b left representative right htime
    have hc := travelingRiemann_affineFlux_continuousAt_zero
      a b left representative right htime
    simp only [smul_eq_mul] at hv hc
    refine ⟨hv, hc, ?_, ?_⟩
    · simpa only [hv] using hc.continuousWithinAt.tendsto (s := Set.Iio (0 : ℝ))
    · simpa only [hv] using hc.continuousWithinAt.tendsto (s := Set.Ioi (0 : ℝ))
  · intro duration hduration
    exact scalarAffineRiemann_flux_timeAverage a b left representative right hduration

private theorem linearCommonFlux
    {m : ℕ} (coefficient : Matrix (Fin m) (Fin m) ℝ)
    (basis : Module.Basis (Fin m) ℝ (Fin m → ℝ)) (speeds : Fin m → ℝ)
    (heigen : ∀ p, coefficient.mulVec (basis p) = speeds p • basis p)
    (left right : Fin m → ℝ) :
    affineRiemannInterfaceFlux coefficient 0 basis speeds left right =
      linearGodunovFlux coefficient basis speeds left right := by
  have hbase := (linearRiemannTraceFlux
    coefficient basis speeds heigen left right).trans
      (linearGodunovFlux_eq_left_flux_add_negative_waves coefficient basis speeds left right).symm
  have hray := linearRiemannSolution_rayZero basis speeds left left right
    (show (0 : ℝ) < 1 from zero_lt_one)
  simpa only [affineRiemannInterfaceFlux, affineMatrixFlux, add_zero, hray] using hbase

private theorem forwardFluxBalanceLinear : linearForwardRectangleBalanceTarget := by
  intro m _hm coefficient basis speeds heigen left right representative _hrep
  dsimp only
  have hcommon := linearCommonFlux coefficient basis speeds heigen left right
  refine ⟨linearRiemannSolution_initial basis speeds left representative right,
    linearRiemannSolution_eq_characteristicEvolution basis speeds left representative right,
    forwardFluxBalance_of_rectangle
      (linearRiemannSolution_isRectangleSolution coefficient basis speeds heigen
        left representative right), ?_, ?_⟩
  · intro time htime
    have hflux := linearRiemannSolution_affineFlux_zeroRay
      coefficient 0 basis speeds heigen left representative right htime
    have hc := linearRiemannSolution_affineFlux_continuousAt_zero
      coefficient 0 basis speeds heigen left representative right htime
    have hlimits := linearRiemannSolution_affineFlux_tendsto_zero
      coefficient 0 basis speeds heigen left representative right htime
    simp only [affineMatrixFlux, add_zero, hcommon] at hflux hc hlimits
    exact ⟨linearRiemannSolution_rayZero basis speeds left representative right htime,
      hflux, hc, hlimits.1, hlimits.2⟩
  · intro duration hduration
    simpa only [affineMatrixFlux, add_zero, hcommon] using
      linearRiemannSolution_affineFlux_timeAverage coefficient 0 basis speeds heigen
        left representative right hduration

/-- The exact model-bound original, including every real
Burgers state pair, scalar affine physical offsets, and all positive finite
dimensions with a complete real eigenbasis and zero or repeated speeds. -/
theorem forwardFluxBalance : ForwardRectangleBalanceSpecification :=
  ⟨forwardFluxBalanceBurgers, forwardFluxBalance_scalarAffine, forwardFluxBalanceLinear⟩

end NumStability
