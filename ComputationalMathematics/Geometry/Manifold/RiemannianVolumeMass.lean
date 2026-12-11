import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeGluing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Actual finite positive compact metric volume mass

Every measure is the literal chart-weighted
gluing of the preceding construction, with its actual restriction theorem.
Local finiteness is derived from continuous density on compact coordinate
balls. Positivity is derived from strict density positivity and actual basis
Haar open positivity. Compactness then gives finite total mass, and genuine
nonemptiness gives positive total mass. The existing standard normalization
instance supplies a probability. No volume/heat/profile fields are assumed.
No tangent norm is changed. Empty model dimension is included; an empty
manifold is excluded only from assertions of positive/probability mass.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
namespace NumStability.Geometry.Manifold.RiemannianVolumeMass

open RiemannianVolumeGluing ChartDensityChangeOfVariables MetricChartDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Actual coordinate density is continuous on its actual target. -/
theorem coordinateDensity_continuousOn (e : Module.Basis ι ℝ E) (a : M) :
    ContinuousOn (coordinateDensity g e a) (chartAt E a).target := by
  have hd : ContinuousOn (metricChartDensity g e a) (chartAt E a).source := by
    intro p hp
    exact (metricChartDensity_contMDiffAt g e a p hp).continuousAt.continuousWithinAt
  exact hd.comp (chartAt E a).symm.continuousOn (fun y hy => (chartAt E a).map_target hy)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Actual coordinate density is strictly positive on its actual target. -/
theorem coordinateDensity_pos (e : Module.Basis ι ℝ E) (a : M) (y : E)
    (hy : y ∈ (chartAt E a).target) : 0 < coordinateDensity g e a y :=
  metricChartDensity_pos g e a ((chartAt E a).symm y) ((chartAt E a).map_target hy)

private theorem chartVolume_apply_subset_source (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (a : M) {S : Set M}
    (hS : MeasurableSet S) (hsub : S ⊆ (chartAt E a).source) :
    chartVolume g e C S = localChartMeasure g e a S :=
  (Measure.restrict_congr_meas (chartAt E a).open_source.measurableSet).mp
    (chartVolume_restrict_chart g e C a) S hsub hS

/-- Each actual point has a genuinely finite-volume open neighborhood. -/
theorem exists_open_finite_chartVolume (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ chartVolume g e C U < (⊤ : ℝ≥0∞) := by
  let c := chartAt E p
  have hcp : c p ∈ c.target := c.map_source (mem_chart_source E p)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp c.open_target (c p) hcp
  let K := Metric.closedBall (c p) (r / 2)
  have hrhalf : 0 < r / 2 := half_pos hr
  have hKsub : K ⊆ c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrsub
  have hK : IsCompact K := isCompact_closedBall _ _
  have hi : IntegrableOn (coordinateDensity g e p) K e.addHaar :=
    ((coordinateDensity_continuousOn g e p).mono hKsub).integrableOn_compact hK
  have hfinite : (∫⁻ y in K, ENNReal.ofReal (coordinateDensity g e p y) ∂e.addHaar) < (⊤ : ℝ≥0∞) :=
    (lintegral_ofReal_le_lintegral_eNorm _).trans_lt
      (hasFiniteIntegral_iff_eNorm.mp hi.hasFiniteIntegral)
  let U : Set M := c.source ∩ c ⁻¹' Metric.ball (c p) (r / 2)
  have hU : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : p ∈ U := ⟨mem_chart_source E p, Metric.mem_ball_self hrhalf⟩
  refine ⟨U, hU, hpU, ?_⟩
  rw [chartVolume_apply_subset_source g e C p hU.measurableSet inter_subset_left,
    localChartMeasure_apply g e p U hU.measurableSet]
  apply lt_of_le_of_lt ?_ hfinite
  calc
    _ ≤ ∫⁻ y in c.target,
        K.indicator (fun y => ENNReal.ofReal (coordinateDensity g e p y)) y ∂e.addHaar := by
      apply setLIntegral_mono' c.open_target.measurableSet
      intro y hy
      by_cases hUy : c.symm y ∈ U
      · have hyball : y ∈ Metric.ball (c p) (r / 2) := by
          have hmem : c (c.symm y) ∈ Metric.ball (c p) (r / 2) := hUy.2
          rwa [c.right_inv hy] at hmem
        have hyK : y ∈ K := Metric.ball_subset_closedBall hyball
        rw [Set.indicator_of_mem hUy, mul_one, Set.indicator_of_mem hyK]
      · rw [Set.indicator_of_notMem hUy, mul_zero]
        exact zero_le
    _ ≤ ∫⁻ y, K.indicator (fun y => ENNReal.ofReal (coordinateDensity g e p y)) y ∂e.addHaar :=
      setLIntegral_le_lintegral _ _
    _ = _ := lintegral_indicator hK.measurableSet _

/-- Local finiteness is a derived named witness, not a global instance. -/
theorem chartVolume_locallyFinite (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) : IsLocallyFiniteMeasure (chartVolume g e C) := by
  constructor
  intro p
  obtain ⟨U, hU, hpU, hfin⟩ := exists_open_finite_chartVolume g e C p
  exact ⟨U, hU.mem_nhds hpU, hfin⟩

omit [FiniteDimensional ℝ E] in
private theorem localChartMeasure_pos_open (e : Module.Basis ι ℝ E) (a : M)
    (U : Set M) (hU : IsOpen U) (hne : (U ∩ (chartAt E a).source).Nonempty) :
    0 < localChartMeasure g e a U := by
  let c := chartAt E a
  let V : Set E := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hU
  have hVne : V.Nonempty := by
    rcases hne with ⟨p, hpU, hpc⟩
    refine ⟨c p, c.map_source hpc, ?_⟩
    change c.symm (c p) ∈ U
    rw [c.left_inv hpc]
    exact hpU
  let f : E → ℝ≥0∞ := fun y => ENNReal.ofReal (coordinateDensity g e a y) *
    U.indicator (fun _ => (1 : ℝ≥0∞)) (c.symm y)
  have hbase : AEMeasurable c.symm (e.addHaar.restrict c.target) :=
    c.symm.continuousOn.aemeasurable c.open_target.measurableSet
  have hf : AEMeasurable f (e.addHaar.restrict c.target) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn
      (coordinateDensity_continuousOn g e a)).aemeasurable c.open_target.measurableSet).mul
      ((measurable_const.indicator hU.measurableSet).comp_aemeasurable hbase)
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hI : (∫⁻ y, f y ∂e.addHaar.restrict c.target) = 0 := by
    simpa only [localChartMeasure_apply g e a U hU.measurableSet] using hzero
  have hae : f =ᵐ[e.addHaar.restrict c.target] 0 := (lintegral_eq_zero_iff' hf).mp hI
  have hN : (e.addHaar.restrict c.target) {y | f y ≠ 0} = 0 := ae_iff.mp hae
  have hVN : V ⊆ {y | f y ≠ 0} := by
    intro y hy
    apply ne_of_gt
    dsimp only [f]
    have hyU : c.symm y ∈ U := hy.2
    rw [Set.indicator_of_mem hyU, mul_one]
    exact ENNReal.ofReal_pos.mpr (coordinateDensity_pos g e a y hy.1)
  have hVzero := measure_mono_null hVN hN
  rw [Measure.restrict_apply hV.measurableSet, inter_eq_left.mpr inter_subset_left] at hVzero
  exact (hV.measure_pos e.addHaar hVne).ne' hVzero

/-- Every genuine nonempty open set has positive constructed metric volume. -/
theorem chartVolume_pos_open (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (U : Set M)
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < chartVolume g e C U := by
  rcases hne with ⟨p, hp⟩
  let W := U ∩ (chartAt E p).source
  have hW : IsOpen W := hU.inter (chartAt E p).open_source
  have hneW : (W ∩ (chartAt E p).source).Nonempty :=
    ⟨p, ⟨hp, mem_chart_source E p⟩, mem_chart_source E p⟩
  have hpos := localChartMeasure_pos_open g e p W hW hneW
  rw [← chartVolume_apply_subset_source g e C p hW.measurableSet inter_subset_right] at hpos
  exact hpos.trans_le (measure_mono inter_subset_left)

/-- Compactness gives finite total mass of the actual constructed volume. -/
theorem chartVolume_finite [CompactSpace M] (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) : chartVolume g e C univ < (⊤ : ℝ≥0∞) := by
  let : IsLocallyFiniteMeasure (chartVolume g e C) := chartVolume_locallyFinite g e C
  exact isCompact_univ.measure_lt_top

/-- Nonemptiness gives positive total mass, with no dimension exclusion. -/
theorem chartVolume_pos [Nonempty M] (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) : 0 < chartVolume g e C univ :=
  chartVolume_pos_open g e C univ isOpen_univ univ_nonempty

/-- Literal mass normalization is genuinely a probability after the actual
finite and positive mass theorems, rather than an assumed volume profile. -/
theorem normalizedChartVolume_probability [CompactSpace M] [Nonempty M]
    (e : Module.Basis ι ℝ E) : IsProbabilityMeasure (normalizedChartVolume g e) := by
  let C := selectedChartCover (E := E) (M := M)
  let μ := chartVolume g e C
  let : IsFiniteMeasure μ := ⟨chartVolume_finite g e C⟩
  let : NeZero μ := ⟨fun h => (chartVolume_pos g e C).ne'
    (by change μ univ = 0; exact congrArg (fun ν : Measure M => ν univ) h)⟩
  change IsProbabilityMeasure ((μ univ)⁻¹ • μ)
  infer_instance

end NumStability.Geometry.Manifold.RiemannianVolumeMass
