import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEntropyFisherBound
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatCoreDerivative
import ComputationalMathematics.MeasureTheory.Function.L2PositiveEntropyContinuity

/-!
# Actual initial-time smooth positive logarithmic Sobolev bound

Original smooth-core heat derivatives identify the actual
weak Laplacian orbit. Strong heat continuity and genuine compact-log compLp
continuity give the actual initial Fisher pairing. Actual bounded entropy
continuity passes the positive-time comparison back to the original input.
No initial Fisher, entropy, graph continuity or LSI profile is supplied.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianSmoothPositiveLogSobolev

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass RiemannianRealHeat
open RiemannianHeatEnergyRange RiemannianHeatEntropyEvolution RiemannianHeatCoreDerivative
open RiemannianHeatEntropyFisherBound RiemannianHeatFisherDerivative RiemannianL2WeakHeatEquation
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear RiemannianSmoothL2Core
open RiemannianClosedGraphGamma RiemannianClosedGraphPositiveTests RiemannianSmoothGammaGraphControl
open FiniteModelMetricBochner FiniteModelUnitTangentCompactness
open NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
open NumStability.MeasureTheory.Function.L2PositiveEntropyContinuity
open NumStability.Probability.Herbst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

omit [T2Space M] in
private theorem inclusion_readout (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e) (f : C(M, ℝ))

omit [T2Space M] in
private theorem inclusion_interval (f : scalarAlgebra (E := E) (M := M)) (a b : ℝ)
    (hf : ∀ p, (f : M → ℝ) p ∈ Icc a b) :
    ∀ᵐ p ∂normalizedChartVolume g e, smoothInclusion g e f p ∈ Icc a b := by
  filter_upwards [inclusion_readout g e f] with p hp
  rw [hp]
  exact hf p

/-- Uniqueness of the TWO already proved actual heat derivatives identifies
the weak Laplacian orbit on every original genuine smooth input. -/
theorem metricHeatWeakLaplacian_on_smooth (f : scalarAlgebra (E := E) (M := M))
    {t : ℝ} (ht : 0 < t) :
    metricHeatWeakLaplacian g e t (smoothInclusion g e f) =
      realMetricHeat g e t (smoothInclusion g e (smoothLaplacian g f)) :=
  (realMetricHeat_hasDerivAt g e (smoothInclusion g e f) ht).unique
    (realMetricHeat_smooth_hasDerivAt g e f ht)

/-- Strong actual heat continuity and the genuine bounded entropy theorem
give entropy convergence to the ORIGINAL positive bounded Lp2 input at0. -/
theorem realMetricHeat_entropy_tendsto_initial
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (a b : ℝ) (ha : 0 < a)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    Tendsto (fun t : ℝ≥0 => entropy (normalizedChartVolume g e) (realMetricHeat g e t u : M → ℝ))
      (𝓝 0) (𝓝 (entropy (normalizedChartVolume g e) (u : M → ℝ))) := by
  have h := (realMetricHeat_stronglyContinuous g e u).tendsto (0 : ℝ≥0)
  change Tendsto (fun t : ℝ≥0 => realMetricHeat g e t u) (𝓝 0) (𝓝 (realMetricHeat g e 0 u)) at h
  rw [realMetricHeat_zero] at h
  exact entropy_tendsto_of_bounded_L2 (normalizedChartVolume g e) (𝓝 (0 : ℝ≥0)) u
    (fun t : ℝ≥0 => realMetricHeat g e t u) a b ha hu
    (fun t => realMetricHeat_ae_interval g e t.property u hu) h

/-- Actual graph orbit and log-composition continuity identify the initial
Fisher limit with the literal original smooth metric Gamma/f integral. -/
theorem heatFisherLogCurve_tendsto_initial_smooth
    (f : scalarAlgebra (E := E) (M := M)) (a b : ℝ) (ha : 0 < a)
    (hf : ∀ p, (f : M → ℝ) p ∈ Icc a b) :
    Tendsto (fun t : ℝ≥0 => heatFisherLogCurve g e (smoothInclusion g e f) t)
      (𝓝[>] 0) (𝓝 (∫ p, gamma g f f p / (f : M → ℝ) p ∂normalizedChartVolume g e)) := by
  let μ := normalizedChartVolume g e
  let u := smoothInclusion g e f
  let z := smoothInclusion g e (smoothLaplacian g f)
  have hu : ∀ᵐ p ∂μ, u p ∈ Icc a b := inclusion_interval g e f a b hf
  have hg : (u,z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) := by
    have h := pair_mem_closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
      ⟨smoothInclusion g e f, ⟨f,rfl⟩⟩
    rwa [laplacianOnL2Domain_apply] at h
  let φ := logExtension a b
  have hφ : ContDiff ℝ ∞ φ := logExtension_contDiff ha
  have hφ0 : φ 0 = 0 := logExtension_zero ha
  obtain ⟨K,hK,hderiv,_,_⟩ := exists_derivative_bounds φ hφ (logExtension_hasCompactSupport ha)
  have hLip : LipschitzWith ⟨K,hK⟩ φ := by
    apply lipschitzWith_of_nnNorm_deriv_le (hφ.differentiable (by simp))
    intro x
    change ‖deriv φ x‖ ≤ K
    simpa only [Real.norm_eq_abs] using hderiv x
  let Φ : Lp ℝ 2 μ → Lp ℝ 2 μ := hLip.compLp hφ0
  have logread (x : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      (Φ x : M → ℝ) =ᵐ[μ] (fun p => Real.log (x p)) := by
    filter_upwards [hLip.coeFn_compLp hφ0 x,hx] with p hp hbound
    change hLip.compLp hφ0 x p = _
    rw [hp]
    exact (logExtension_germ ha hbound).eq_of_nhds
  have plog (v x : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      inner ℝ v (Φ x) = ∫ p, v p * Real.log (x p) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [logread x hx] with p hp
    change Φ x p * v p = v p * Real.log (x p)
    rw [hp,mul_comm]
  have hconstant : -inner ℝ z (Φ u) = ∫ p, gamma g f f p / (f : M → ℝ) p ∂μ := by
    rw [plog z u hu, ← fisherInformation_eq_logarithm_pairing g e u z hg a b ha hu]
    unfold fisherInformation
    rw [closedGraphGamma_on_smooth g e f hg a b hu]
    apply integral_congr_ae
    filter_upwards [gammaClass_readout g e f,inclusion_readout g e f] with p hp hval
    change gammaClass g e f p / smoothInclusion g e f p = _
    rw [hp,hval]
  have hU := (realMetricHeat_stronglyContinuous g e u).tendsto (0 : ℝ≥0)
  change Tendsto (fun t : ℝ≥0 => realMetricHeat g e t u) (𝓝 0) (𝓝 (realMetricHeat g e 0 u)) at hU
  rw [realMetricHeat_zero] at hU
  have hZ := (realMetricHeat_stronglyContinuous g e z).tendsto (0 : ℝ≥0)
  change Tendsto (fun t : ℝ≥0 => realMetricHeat g e t z) (𝓝 0) (𝓝 (realMetricHeat g e 0 z)) at hZ
  rw [realMetricHeat_zero] at hZ
  have hC := ((hLip.continuous_compLp hφ0).tendsto u).comp hU
  have hp : Tendsto (fun t : ℝ≥0 => -inner ℝ (realMetricHeat g e t z) (Φ (realMetricHeat g e t u)))
      (𝓝 0) (𝓝 (-inner ℝ z (Φ u))) := (hZ.inner hC).neg
  rw [hconstant] at hp
  apply (hp.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have he := metricHeatWeakLaplacian_on_smooth g e f htR
  change -inner ℝ (realMetricHeat g e t z) (Φ (realMetricHeat g e t u)) =
    -(∫ p, metricHeatWeakLaplacian g e t u p * Real.log (realMetricHeat g e t u p) ∂μ)
  have he' : metricHeatWeakLaplacian g e t u = realMetricHeat g e t z := he
  rw [plog (realMetricHeat g e t z) (realMetricHeat g e t u)
    (realMetricHeat_ae_interval g e t.property u hu), he']

/-- The actual positive-time entropy/Fisher bound passes through the
proved initial limits to the ORIGINAL smooth positive-input LSI. -/
theorem smooth_positive_logSobolev [PreconnectedSpace M]
    (f : scalarAlgebra (E := E) (M := M)) (a b : ℝ) (ha : 0 < a)
    (hf : ∀ p, (f : M → ℝ) p ∈ Icc a b) (hc : 0 < completedRicciLowerConstant g) :
    entropy (normalizedChartVolume g e) (f : M → ℝ) ≤
      (∫ p, gamma g f f p / (f : M → ℝ) p ∂normalizedChartVolume g e) /
        (2 * completedRicciLowerConstant g) := by
  let μ := normalizedChartVolume g e
  let u := smoothInclusion g e f
  have hu : ∀ᵐ p ∂μ, u p ∈ Icc a b := inclusion_interval g e f a b hf
  have hE : Tendsto (fun t : ℝ≥0 => entropy μ (realMetricHeat g e t u : M → ℝ))
      (𝓝[>] 0) (𝓝 (entropy μ (u : M → ℝ))) :=
    (realMetricHeat_entropy_tendsto_initial g e u a b ha hu).mono_left nhdsWithin_le_nhds
  have hF := (heatFisherLogCurve_tendsto_initial_smooth g e f a b ha hf).div_const
    (2 * completedRicciLowerConstant g)
  have h := le_of_tendsto_of_tendsto hE hF (show ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      entropy μ (realMetricHeat g e t u : M → ℝ) ≤ heatFisherLogCurve g e u t /
        (2 * completedRicciLowerConstant g) from by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    exact heat_entropy_le_fisher_at_positive_time g e u a b ha hu hc t htR)
  rw [entropy_congr_ae μ (inclusion_readout g e f)] at h
  exact h

end NumStability.Geometry.Manifold.RiemannianSmoothPositiveLogSobolev
