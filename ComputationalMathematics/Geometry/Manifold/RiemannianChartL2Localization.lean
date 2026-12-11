import ComputationalMathematics.Geometry.Manifold.RiemannianNormalizedChartTransport
import ComputationalMathematics.MeasureTheory.Function.HaarYoungL1L2
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Order.Compact

/-!
# Measurable L2 localization in the actual normalized Riemannian chart

The forward chart is extended measurably by zero off its genuine source.
The actual inverse-chart measure identity then gives its exact pushforward,
not merely an integral identity for continuous test functions. Consequently
arbitrary measurable weighted-L2 classes, including mollifier errors, lift
into the SAME normalized manifold L2. A compactly supported coordinate cutoff
has an actual uniform density bound, independent of the L2 input. This yields
a bounded linear localization map and transfers genuine strong Haar-L2 limits.
No approximation, PDE, H1, Poincare, kernel or chart-transport conclusion is
assumed. Original finite E/Pi/tangent/L2 norms and dimension zero are retained.
Nonempty M is the actual hypothesis used by the existing normalized probability
construction; no positive-dimension or orientability hypothesis is introduced.
Global finite-partition energy estimates and the completed-energy lift remain
subsequent obligations.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
namespace NumStability.Geometry.Manifold.RiemannianChartL2Localization

open RiemannianNormalizedChartTransport RiemannianVolumeMass RiemannianVolumeGluing
open BasisChartCoordinates BasisChartDifferentialTransport MetricChartDensity
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts
open NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [Nonempty M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A measurable extension of the actual forward chart, not an extension of
its inverse or a replacement charted-space structure. -/
def chartCoordinates (e : Module.Basis (Fin n) ℝ E) (a : M) : M → (Fin n → ℝ) :=
  by
    classical
    exact (chartAt E a).source.piecewise (fun p => e.equivFunL ((chartAt E a) p)) (fun _ => 0)

omit [FiniteDimensional ℝ E] [CompactSpace M] [Nonempty M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [MeasurableSpace E] [BorelSpace E] in
/-- Only continuity on the genuine source is used to obtain a globally
measurable forward readout. -/
theorem chartCoordinates_measurable (e : Module.Basis (Fin n) ℝ E) (a : M) :
    Measurable (chartCoordinates e a) := by
  classical
  exact (e.equivFunL.continuous.comp_continuousOn (chartAt E a).continuousOn).measurable_piecewise
    continuousOn_const (chartAt E a).open_source.measurableSet

omit [CompactSpace M] [Nonempty M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem coordinates_inverse (e : Module.Basis (Fin n) ℝ E) (a : M)
    (z : Fin n → ℝ) (hz : z ∈ basisChartTarget e a) :
    chartCoordinates e a (basisInverseChart e a z) = z := by
  classical
  have hp : basisInverseChart e a z ∈ (chartAt E a).source :=
    (chartAt E a).map_target hz
  rw [chartCoordinates, Set.piecewise_eq_of_mem _ _ _ hp]
  simp only [basisInverseChart, Function.comp_apply, (chartAt E a).right_inv hz,
    e.equivFunL.apply_symm_apply]

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] [Nonempty M] in
private theorem inverse_aemeasurable (e : Module.Basis (Fin n) ℝ E) (a : M) :
    AEMeasurable (basisInverseChart e a)
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) := by
  have hi : ContinuousOn (basisInverseChart e a) (basisChartTarget e a) :=
    (chartAt E a).symm.continuousOn.comp e.equivFunL.symm.continuous.continuousOn
      (fun _ hz => hz)
  exact (hi.aemeasurable (basisChartTarget_isOpen e a).measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem ae_target (e : Module.Basis (Fin n) ℝ E) (a : M) :
    ∀ᵐ z ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a),
      z ∈ basisChartTarget e a :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (basisChartTarget_isOpen e a).measurableSet)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem coordinateMeasure_ac_haar (e : Module.Basis (Fin n) ℝ E) (a : M) :
    metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) ≪
      (Pi.basisFun ℝ (Fin n)).addHaar :=
  (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict

private theorem inv_mass_ne_top (e : Module.Basis (Fin n) ℝ E) :
    ((selectedChartVolume g e) univ)⁻¹ ≠ (⊤ : ℝ≥0∞) :=
  ENNReal.inv_ne_top.mpr (chartVolume_pos g e
    (selectedChartCover (E := E) (M := M))).ne'

set_option backward.isDefEq.respectTransparency false in
omit [Nonempty M] in
/-- The actual measurable forward coordinates transport the actual normalized
chart restriction to the literal normalized sqrt-det coordinate measure.
This applies to arbitrary measurable inputs, not just continuous tests. -/
theorem map_normalized_restrict_chart (e : Module.Basis (Fin n) ℝ E) (a : M) :
    Measure.map (chartCoordinates e a)
      ((normalizedChartVolume g e).restrict (chartAt E a).source) =
      ((selectedChartVolume g e) univ)⁻¹ •
        metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  rw [normalizedVolume_restrict_chart_eq_basisMap,
    Measure.map_smul (hf := (chartCoordinates_measurable e a).aemeasurable),
    AEMeasurable.map_map_of_aemeasurable
      (chartCoordinates_measurable e a).aemeasurable (inverse_aemeasurable g e a)]
  congr 1
  calc
    Measure.map (chartCoordinates e a ∘ basisInverseChart e a)
        (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) =
      Measure.map id (metricCoordinateMeasure (basisCoordinateMetric g e a)
        (basisChartTarget e a)) := Measure.map_congr (by
          filter_upwards [ae_target g e a] with z hz
          exact coordinates_inverse e a z hz)
    _ = _ := Measure.map_id

/-- The literal supported pullback of a coordinate scalar. The source
indicator prevents any use of inverse/forward chart identities off the chart. -/
def supportedPullback (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : (Fin n → ℝ) → ℝ) : M → ℝ :=
  (chartAt E a).source.indicator (f ∘ chartCoordinates e a)

set_option backward.isDefEq.respectTransparency false in
/-- Genuine weighted coordinate L2 membership gives actual normalized manifold
L2 membership for the measurable supported pullback. -/
theorem supportedPullback_memLp (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (metricCoordinateMeasure (basisCoordinateMetric g e a)
      (basisChartTarget e a))) :
    MemLp (supportedPullback e a f) 2 (normalizedChartVolume g e) := by
  have hscaled := hf.smul_measure (inv_mass_ne_top g e)
  have hm : MemLp f 2 (Measure.map (chartCoordinates e a)
      ((normalizedChartVolume g e).restrict (chartAt E a).source)) := by
    rw [map_normalized_restrict_chart]
    exact hscaled
  exact (memLp_indicator_iff_restrict (chartAt E a).open_source.measurableSet.nullMeasurableSet).mpr
    (hm.comp_of_map (chartCoordinates_measurable e a).aemeasurable)

set_option backward.isDefEq.respectTransparency false in
omit [Nonempty M] in
/-- Exact actual square-integral transport. Measurability is derived from the
weighted L2 input; no continuity or integrability profile is supplied. -/
theorem integral_sq_supportedPullback (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (metricCoordinateMeasure (basisCoordinateMetric g e a)
      (basisChartTarget e a))) :
    (∫ p, supportedPullback e a f p ^ 2 ∂normalizedChartVolume g e) =
      ((selectedChartVolume g e).real univ)⁻¹ *
        ∫ z, f z ^ 2
          ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  have hs : (fun p => supportedPullback e a f p ^ 2) =
      (chartAt E a).source.indicator (fun p => f (chartCoordinates e a p) ^ 2) := by
    funext p
    by_cases hp : p ∈ (chartAt E a).source
    · simp only [supportedPullback, Set.indicator_of_mem hp, Function.comp_apply]
    · simp only [supportedPullback, Set.indicator_of_notMem hp, zero_pow (by decide : 2 ≠ 0)]
  rw [hs, integral_indicator (chartAt E a).open_source.measurableSet]
  have hfm : AEStronglyMeasurable (fun z => f z ^ 2)
      (Measure.map (chartCoordinates e a)
        ((normalizedChartVolume g e).restrict (chartAt E a).source)) := by
    rw [map_normalized_restrict_chart]
    exact (hf.aestronglyMeasurable.pow 2).smul_measure _
  rw [← integral_map (chartCoordinates_measurable e a).aemeasurable hfm,
    map_normalized_restrict_chart, integral_smul_measure]
  simp only [ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem density_continuousOn (e : Module.Basis (Fin n) ℝ E) (a : M) :
    ContinuousOn (metricDensity (basisCoordinateMetric g e a)) (basisChartTarget e a) := by
  have hd : ContMDiffOn (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (metricChartDensity g e a)
      (chartAt E a).source := fun p hp =>
    (metricChartDensity_contMDiffAt g e a p hp).contMDiffWithinAt
  have he : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  have hi : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ (basisInverseChart e a)
      (basisChartTarget e a) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp he (fun _ hz => hz)
  exact (hd.comp hi (fun _ hz => (chartAt E a).map_target hz)).continuousOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The actual compact cutoff and actual metric density supply a uniform
nonnegative square-weight bound, BEFORE any L2 input is chosen. -/
theorem exists_cutoff_density_bound (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ basisChartTarget e a,
      metricDensity (basisCoordinateMetric g e a) z * σ z ^ 2 ≤ B := by
  obtain ⟨A, hA⟩ := hc.bddAbove_image
    (((density_continuousOn g e a).mono hsub).mul (hσ.pow 2).continuousOn)
  refine ⟨max A 0, le_max_right _ _, fun z hz => ?_⟩
  by_cases hs : z ∈ tsupport σ
  · exact (hA (mem_image_of_mem _ hs)).trans (le_max_left _ _)
  · have hzero : σ z = 0 := image_eq_zero_of_notMem_tsupport hs
    simp only [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact le_max_right _ _

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoff_coordinate_memLp (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (B : ℝ) (_hB : 0 ≤ B)
    (hb : ∀ z ∈ basisChartTarget e a,
      metricDensity (basisCoordinateMetric g e a) z * σ z ^ 2 ≤ B)
    (u : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) :
    MemLp (fun z => σ z * u z) 2
      (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) := by
  let T := basisChartTarget e a
  let ρ := metricDensity (basisCoordinateMetric g e a)
  have hρ := density_continuousOn g e a
  have hu : IntegrableOn (fun z => u z ^ 2) T (Pi.basisFun ℝ (Fin n)).addHaar :=
    (Lp.memLp u).integrable_sq.restrict
  have hm : AEStronglyMeasurable (fun z => ρ z * (σ z * u z) ^ 2)
      ((Pi.basisFun ℝ (Fin n)).addHaar.restrict T) :=
    (hρ.aestronglyMeasurable (basisChartTarget_isOpen e a).measurableSet).mul
      ((hσ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)).pow 2).restrict
  have hi : IntegrableOn (fun z => ρ z * (σ z * u z) ^ 2) T
      (Pi.basisFun ℝ (Fin n)).addHaar := (hu.const_mul B).mono' hm (by
    filter_upwards [ae_restrict_mem (basisChartTarget_isOpen e a).measurableSet] with z hz
    have hρz : 0 ≤ ρ z := Real.sqrt_nonneg _
    have hnonneg : 0 ≤ ρ z * (σ z * u z) ^ 2 := mul_nonneg hρz (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      ρ z * (σ z * u z) ^ 2 = (ρ z * σ z ^ 2) * u z ^ 2 := by ring
      _ ≤ B * u z ^ 2 := mul_le_mul_of_nonneg_right (hb z hz) (sq_nonneg _))
  have hweighted : Integrable (fun z => (σ z * u z) ^ 2)
      (metricCoordinateMeasure (basisCoordinateMetric g e a) T) :=
    (integrable_localCoordinateMeasure_iff (Pi.basisFun ℝ (Fin n)) T
      (basisChartTarget_isOpen e a) ρ (fun z => (σ z * u z) ^ 2) hρ
      (fun _ _ => Real.sqrt_nonneg _)).mpr hi
  exact (memLp_two_iff_integrable_sq
    ((hσ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)).mono_ac
      (coordinateMeasure_ac_haar g e a))).mpr hweighted

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoff_coordinate_bound (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z ∈ basisChartTarget e a,
      metricDensity (basisCoordinateMetric g e a) z * σ z ^ 2 ≤ B)
    (u : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) :
    (∫ z, (σ z * u z) ^ 2
      ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) ≤
        B * ‖u‖ ^ 2 := by
  have hmem := cutoff_coordinate_memLp g e a σ hσ B hB hb u
  change (∫ z, (σ z * u z) ^ 2 ∂localCoordinateMeasure (Pi.basisFun ℝ (Fin n))
    (basisChartTarget e a) (metricDensity (basisCoordinateMetric g e a))) ≤ B * ‖u‖ ^ 2
  rw [integral_localCoordinateMeasure (Pi.basisFun ℝ (Fin n)) _
    (basisChartTarget_isOpen e a) _ _ (density_continuousOn g e a)
      (fun _ _ => Real.sqrt_nonneg _)]
  have hi := (integrable_localCoordinateMeasure_iff (Pi.basisFun ℝ (Fin n)) _
    (basisChartTarget_isOpen e a) _ _ (density_continuousOn g e a)
      (fun _ _ => Real.sqrt_nonneg _)).mp hmem.integrable_sq
  have hu := (Lp.memLp u).integrable_sq
  calc
    _ ≤ ∫ z in basisChartTarget e a, B * u z ^ 2 ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
      apply integral_mono_ae hi (hu.restrict.const_mul B)
      filter_upwards [ae_restrict_mem (basisChartTarget_isOpen e a).measurableSet] with z hz
      calc
        _ = (metricDensity (basisCoordinateMetric g e a) z * σ z ^ 2) * u z ^ 2 := by ring
        _ ≤ B * u z ^ 2 := mul_le_mul_of_nonneg_right (hb z hz) (sq_nonneg _)
    _ ≤ ∫ z, B * u z ^ 2 ∂(Pi.basisFun ℝ (Fin n)).addHaar :=
      setIntegral_le_integral (hu.const_mul B) (Eventually.of_forall fun _ => mul_nonneg hB (sq_nonneg _))
    _ = B * ‖u‖ ^ 2 := by
      rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun z => by
        change u z ^ 2 = u z * u z; ring)

/-- The same actual cutoff-weighted pullback, as a genuine normalized L2 class. -/
def cutoffL2 (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a)
    (u : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) : Lp ℝ 2 (normalizedChartVolume g e) :=
  let B := (exists_cutoff_density_bound g e a σ hσ hc hsub).choose
  let hB := (exists_cutoff_density_bound g e a σ hσ hc hsub).choose_spec
  (supportedPullback_memLp g e a _
    (cutoff_coordinate_memLp g e a σ hσ B hB.1 hB.2 u)).toLp
      (supportedPullback e a (fun z => σ z * u z))

/-- Actual representative identity; the chosen Lp representative is not
claimed smooth. Smooth approximants will use the literal coordinate formula. -/
theorem cutoffL2_ae (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a)
    (u : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) :
    (cutoffL2 g e a σ hσ hc hsub u : M → ℝ) =ᵐ[normalizedChartVolume g e]
      supportedPullback e a (fun z => σ z * u z) := by
  let B := (exists_cutoff_density_bound g e a σ hσ hc hsub).choose
  have hB := (exists_cutoff_density_bound g e a σ hσ hc hsub).choose_spec
  exact (supportedPullback_memLp g e a _
    (cutoff_coordinate_memLp g e a σ hσ B hB.1 hB.2 u)).coeFn_toLp

/-- A cutoff-dependent finite bound, independent of every subsequent Haar-L2
input. It is derived from the actual compact density bound and normalization. -/
theorem exists_cutoffL2_sq_bound (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a) :
    ∃ C ≥ (0 : ℝ), ∀ u : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar,
      ‖cutoffL2 g e a σ hσ hc hsub u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  let B := (exists_cutoff_density_bound g e a σ hσ hc hsub).choose
  have hB := (exists_cutoff_density_bound g e a σ hσ hc hsub).choose_spec
  let q := ((selectedChartVolume g e).real univ)⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr ENNReal.toReal_nonneg
  refine ⟨q * B, mul_nonneg hq hB.1, fun u => ?_⟩
  have hmem := cutoff_coordinate_memLp g e a σ hσ B hB.1 hB.2 u
  calc
    ‖cutoffL2 g e a σ hσ hc hsub u‖ ^ 2 =
        ∫ p, supportedPullback e a (fun z => σ z * u z) p ^ 2
          ∂normalizedChartVolume g e := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [cutoffL2_ae g e a σ hσ hc hsub u] with p hp
      change cutoffL2 g e a σ hσ hc hsub u p * cutoffL2 g e a σ hσ hc hsub u p = _
      rw [hp]; ring
    _ = q * ∫ z, (σ z * u z) ^ 2
        ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) :=
      integral_sq_supportedPullback g e a _ hmem
    _ ≤ q * (B * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (cutoff_coordinate_bound g e a σ hσ B hB.1 hB.2 u) hq
    _ = _ := by ring


set_option backward.isDefEq.respectTransparency false in
omit [Nonempty M] in
theorem supportedPullback_congr_of_coordinate_ae (e : Module.Basis (Fin n) ℝ E) (a : M)
    {f h : (Fin n → ℝ) → ℝ}
    (heq : f =ᵐ[metricCoordinateMeasure (basisCoordinateMetric g e a)
      (basisChartTarget e a)] h) :
    supportedPullback e a f =ᵐ[normalizedChartVolume g e] supportedPullback e a h := by
  have hm : f =ᵐ[Measure.map (chartCoordinates e a)
      ((normalizedChartVolume g e).restrict (chartAt E a).source)] h := by
    rw [map_normalized_restrict_chart]
    exact Measure.ae_smul_measure heq _
  have hh := ae_eq_comp (chartCoordinates_measurable e a).aemeasurable hm
  filter_upwards [(ae_restrict_iff' (chartAt E a).open_source.measurableSet).mp hh] with p hp
  by_cases hs : p ∈ (chartAt E a).source
  · simpa only [supportedPullback, Set.indicator_of_mem hs, Function.comp_apply] using hp hs
  · simp only [supportedPullback, Set.indicator_of_notMem hs]

omit [Nonempty M] in
private theorem supportedPullback_congr_ae (e : Module.Basis (Fin n) ℝ E) (a : M)
    {f h : (Fin n → ℝ) → ℝ}
    (heq : f =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar] h) :
    supportedPullback e a f =ᵐ[normalizedChartVolume g e] supportedPullback e a h :=
  supportedPullback_congr_of_coordinate_ae g e a
    ((coordinateMeasure_ac_haar g e a).ae_le heq)

private theorem cutoffL2_add (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a)
    (u v : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) :
    cutoffL2 g e a σ hσ hc hsub (u + v) =
      cutoffL2 g e a σ hσ hc hsub u + cutoffL2 g e a σ hσ hc hsub v := by
  have hh : (fun z => σ z * (u + v) z) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
      (fun z => σ z * (u z + v z)) := by
    filter_upwards [Lp.coeFn_add u v] with z hz
    change (u + v) z = u z + v z at hz
    rw [hz]
  apply Lp.ext
  filter_upwards [cutoffL2_ae g e a σ hσ hc hsub (u + v),
    cutoffL2_ae g e a σ hσ hc hsub u, cutoffL2_ae g e a σ hσ hc hsub v,
    Lp.coeFn_add (cutoffL2 g e a σ hσ hc hsub u) (cutoffL2 g e a σ hσ hc hsub v),
    supportedPullback_congr_ae g e a hh] with p hp hu hv hadd hh'
  change (cutoffL2 g e a σ hσ hc hsub u + cutoffL2 g e a σ hσ hc hsub v) p =
    cutoffL2 g e a σ hσ hc hsub u p + cutoffL2 g e a σ hσ hc hsub v p at hadd
  rw [hadd, hp, hu, hv, hh']
  by_cases hs : p ∈ (chartAt E a).source
  · simp only [supportedPullback, Set.indicator_of_mem hs, Function.comp_apply]
    ring
  · simp only [supportedPullback, Set.indicator_of_notMem hs, zero_add]

private theorem cutoffL2_smul (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a)
    (c : ℝ) (u : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar) :
    cutoffL2 g e a σ hσ hc hsub (c • u) = c • cutoffL2 g e a σ hσ hc hsub u := by
  have hh : (fun z => σ z * (c • u) z) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
      (fun z => σ z * (c * u z)) := by
    filter_upwards [Lp.coeFn_smul c u] with z hz
    change (c • u) z = c * u z at hz
    rw [hz]
  apply Lp.ext
  filter_upwards [cutoffL2_ae g e a σ hσ hc hsub (c • u),
    cutoffL2_ae g e a σ hσ hc hsub u,
    Lp.coeFn_smul c (cutoffL2 g e a σ hσ hc hsub u),
    supportedPullback_congr_ae g e a hh] with p hp hu hsmul hh'
  change (c • cutoffL2 g e a σ hσ hc hsub u) p = c * cutoffL2 g e a σ hσ hc hsub u p at hsmul
  rw [hsmul, hp, hu, hh']
  by_cases hs : p ∈ (chartAt E a).source
  · simp only [supportedPullback, Set.indicator_of_mem hs, Function.comp_apply]
    ring
  · simp only [supportedPullback, Set.indicator_of_notMem hs, mul_zero]

/-- Actual bounded linear cutoff localization on the original Haar L2 and
normalized manifold L2 spaces. No operator-norm estimate is supplied. -/
def cutoffL2CLM (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a) :
    Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar →L[ℝ] Lp ℝ 2 (normalizedChartVolume g e) := by
  let L : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar →ₗ[ℝ]
      Lp ℝ 2 (normalizedChartVolume g e) :=
    { toFun := cutoffL2 g e a σ hσ hc hsub
      map_add' := cutoffL2_add g e a σ hσ hc hsub
      map_smul' := cutoffL2_smul g e a σ hσ hc hsub }
  let C := (exists_cutoffL2_sq_bound g e a σ hσ hc hsub).choose
  have hC := (exists_cutoffL2_sq_bound g e a σ hσ hc hsub).choose_spec
  refine L.mkContinuous (Real.sqrt C) (fun u => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  calc
    ‖L u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := hC.2 u
    _ = (Real.sqrt C * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC.1]

/-- Strong convergence of any actual Haar-L2 sequence transfers through the
actual normalized chart cutoff. This applies in particular to the genuine
positive unit-mass mollifier sequence, without pointwise convergence inputs. -/
theorem cutoffL2_tendsto (e : Module.Basis (Fin n) ℝ E) (a : M)
    (σ : (Fin n → ℝ) → ℝ) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hsub : tsupport σ ⊆ basisChartTarget e a)
    {α : Type*} {F : Filter α}
    {u : α → Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar}
    {v : Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar} (hu : Tendsto u F (𝓝 v)) :
    Tendsto (fun k => cutoffL2 g e a σ hσ hc hsub (u k)) F
      (𝓝 (cutoffL2 g e a σ hσ hc hsub v)) :=
  (cutoffL2CLM g e a σ hσ hc hsub).continuous.continuousAt.tendsto.comp hu

end NumStability.Geometry.Manifold.RiemannianChartL2Localization
