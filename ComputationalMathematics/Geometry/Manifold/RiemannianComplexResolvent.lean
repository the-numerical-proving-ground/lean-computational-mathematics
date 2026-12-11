import ComputationalMathematics.MeasureTheory.Function.L2ComplexOperator
import ComputationalMathematics.Geometry.Manifold.RiemannianResolvent
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The actual complex Riemannian resolvent

The actual real metric resolvent extends to the existing complex L2 space
of the same actual normalized metric volume. Every positivity, contraction
and density premise is discharged from the constructed geometric operator.
Real-part and imaginary-part identities give injection; actual Hilbert
adjoint duality gives dense range. No functional calculus, heat, Markov or
concentration profile is supplied, and no original L2 norm changes.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace NumStability.Geometry.Manifold.RiemannianComplexResolvent
open RiemannianVolumeGluing RiemannianResolvent
open NumStability.MeasureTheory.Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩


set_option backward.isDefEq.respectTransparency false in
/-- Positivity is proved for the actual real metric resolvent. -/
theorem realMetricResolvent_isPositive : (metricResolvent g e).IsPositive := by
  refine ⟨metricResolvent_symmetric g e, ?_⟩
  intro u
  exact metricResolvent_nonneg g e u

/-- The genuine real resolvent has operator norm at most one. -/
theorem realMetricResolvent_opNorm_le_one : ‖metricResolvent g e‖ ≤ 1 := by
  apply (metricResolvent g e).opNorm_le_bound (by norm_num)
  intro u
  simpa only [one_mul] using metricResolvent_norm_le g e u

set_option backward.isDefEq.respectTransparency false in
/-- The actual complex-linear extension of the actual geometric resolvent. -/
def complexMetricResolvent : Lp ℂ 2 (normalizedChartVolume g e) →L[ℂ]
    Lp ℂ 2 (normalizedChartVolume g e) :=
  L2ComplexOperator.complexification (normalizedChartVolume g e) (metricResolvent g e)

/-- Real Hermitian positivity gives actual complex Hermitian positivity. -/
theorem complexMetricResolvent_isPositive : (complexMetricResolvent g e).IsPositive :=
  L2ComplexOperator.complexification_isPositive (normalizedChartVolume g e)
    (metricResolvent g e) (realMetricResolvent_isPositive g e)

/-- Complexification preserves the actual operator-norm bound. -/
theorem complexMetricResolvent_opNorm_le_one : ‖complexMetricResolvent g e‖ ≤ 1 := by
  change ‖L2ComplexOperator.complexification (normalizedChartVolume g e) (metricResolvent g e)‖ ≤ 1
  rw [L2ComplexOperator.norm_complexification]
  exact realMetricResolvent_opNorm_le_one g e

/-- The complex operator agrees with the actual real operator on included data. -/
theorem complexMetricResolvent_ofReal (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    complexMetricResolvent g e (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f) =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (metricResolvent g e f) :=
  L2ComplexOperator.complexification_ofReal (normalizedChartVolume g e) (metricResolvent g e) f

set_option backward.isDefEq.respectTransparency false in
/-- Actual coordinate injection and the actual real zero-kernel theorem
prove complex injection, without an additional operator-domain premise. -/
theorem complexMetricResolvent_injective : Function.Injective (complexMetricResolvent g e) := by
  intro f h heq
  have hr := congrArg (L2ComplexCoordinates.realPart (normalizedChartVolume g e)) heq
  have hi := congrArg (L2ComplexCoordinates.imaginaryPart (normalizedChartVolume g e)) heq
  change L2ComplexCoordinates.realPart (normalizedChartVolume g e)
    (L2ComplexOperator.complexification (normalizedChartVolume g e) (metricResolvent g e) f) =
    L2ComplexCoordinates.realPart (normalizedChartVolume g e)
    (L2ComplexOperator.complexification (normalizedChartVolume g e) (metricResolvent g e) h) at hr
  change L2ComplexCoordinates.imaginaryPart (normalizedChartVolume g e)
    (L2ComplexOperator.complexification (normalizedChartVolume g e) (metricResolvent g e) f) =
    L2ComplexCoordinates.imaginaryPart (normalizedChartVolume g e)
    (L2ComplexOperator.complexification (normalizedChartVolume g e) (metricResolvent g e) h) at hi
  rw [L2ComplexOperator.realPart_complexification, L2ComplexOperator.realPart_complexification] at hr
  rw [L2ComplexOperator.imaginaryPart_complexification, L2ComplexOperator.imaginaryPart_complexification] at hi
  exact L2ComplexCoordinates.coordinates_injective (normalizedChartVolume g e)
    (Prod.ext (metricResolvent_injective g e hr) (metricResolvent_injective g e hi))

/-- The constructed complex operator equals its genuine Hilbert adjoint. -/
theorem complexMetricResolvent_adjoint :
    ContinuousLinearMap.adjoint (complexMetricResolvent g e) = complexMetricResolvent g e :=
  (complexMetricResolvent_isPositive g e).isSelfAdjoint

set_option backward.isDefEq.respectTransparency false in
/-- Actual selfadjointness and actual injection give actual dense image. -/
theorem complexMetricResolvent_denseRange : DenseRange (complexMetricResolvent g e) := by
  have hk : (complexMetricResolvent g e).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (complexMetricResolvent_injective g e)
  have ho := ContinuousLinearMap.orthogonal_ker (complexMetricResolvent g e)
  rw [hk, Submodule.bot_orthogonal_eq_top, complexMetricResolvent_adjoint] at ho
  change Dense ((complexMetricResolvent g e).range : Set (Lp ℂ 2 (normalizedChartVolume g e)))
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr ho.symm

omit [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized probability has a genuine nonzero constant complex
L2 vector, including a zero-dimensional singleton manifold. This discharges
the nontrivial-Hilbert premise of the actual complex functional calculus. -/
theorem complexL2_nontrivial : Nontrivial (Lp ℂ 2 (normalizedChartVolume g e)) := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) :=
    RiemannianVolumeMass.normalizedChartVolume_probability g e
  have hn : ‖Lp.const (2 : ℝ≥0∞) (normalizedChartVolume g e) (1 : ℂ)‖ = 1 := by
    simpa using Lp.norm_const' (μ := normalizedChartVolume g e) (p := (2 : ℝ≥0∞))
      (c := (1 : ℂ)) (by norm_num) (by norm_num)
  refine ⟨⟨Lp.const (2 : ℝ≥0∞) (normalizedChartVolume g e) (1 : ℂ), 0, ?_⟩⟩
  intro hz
  rw [hz, norm_zero] at hn
  norm_num at hn

end NumStability.Geometry.Manifold.RiemannianComplexResolvent
