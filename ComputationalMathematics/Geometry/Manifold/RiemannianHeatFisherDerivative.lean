import ComputationalMathematics.Geometry.Manifold.RiemannianHeatFisherPairing
import ComputationalMathematics.MeasureTheory.Function.L2CompositionPathDerivative

/-!
# Actual heat Fisher time differentiation and its Ricci differential bound

The actual logarithm/Laplacian pairing defines a literal
scalar heat curve which agrees with the actual constructed Fisher integral at
positive times. Genuine Lp2 path calculus and the actual closed-graph pairing
derive its time derivative and all-sign Ricci differential inequality.
No spatial smoothness, Fisher flow or superposition Frechet profile is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianHeatFisherDerivative

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianRealHeat
open RiemannianHeatEnergyRange RiemannianHeatEntropyEvolution RiemannianHeatGraphEnergyApproximation
open RiemannianHeatLaplacianDerivative RiemannianClosedGraphGamma RiemannianHeatFisherPairing
open RiemannianClosedGraphFisherCurvature RiemannianClosedGraphPositiveTests RiemannianHeatFisherEntropy
open RiemannianL2WeakHeatEquation FiniteModelUnitTangentCompactness
open NumStability.MeasureTheory.Function.BoundedL2Product
open NumStability.MeasureTheory.Function.L2CompositionSecants
open NumStability.MeasureTheory.Function.L2CompositionPathDerivative
open NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- The literal scalar logarithm/Laplacian pairing curve. Its identity with
actual Fisher information is asserted only at positive times below. -/
def heatFisherLogCurve (u : Lp ℝ 2 (normalizedChartVolume g e)) (t : ℝ) : ℝ :=
  -(∫ p, metricHeatWeakLaplacian g e t u p * Real.log (realMetricHeat g e t u p)
    ∂normalizedChartVolume g e)

/-- At every positive time this literal curve is the ACTUAL Fisher integral. -/
theorem heatFisherLogCurve_eq_heatFisherInformation
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (a b : ℝ) (ha : 0 < a)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) (t : ℝ) (ht : 0 < t) :
    heatFisherLogCurve g e u t = heatFisherInformation g e u a b hu t ht := by
  exact (fisherInformation_eq_logarithm_pairing g e (realMetricHeat g e t u)
    (metricHeatWeakLaplacian g e t u) (heat_pair_mem_closedGraph g e u ht)
    a b ha (realMetricHeat_ae_interval g e ht.le u hu)).symm

/-- Actual positive-time Fisher nonnegativity transfers to the SAME scalar curve. -/
theorem heatFisherLogCurve_nonneg
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (a b : ℝ) (ha : 0 < a)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) (t : ℝ) (ht : 0 < t) :
    0 ≤ heatFisherLogCurve g e u t := by
  rw [heatFisherLogCurve_eq_heatFisherInformation g e u a b ha hu t ht]
  exact heatFisherInformation_nonneg g e u a b ha hu t ht

/-- The actual Lp2 heat and Laplacian derivatives, genuine logarithm path
chain and actual closed-graph pairing give the exact Fisher time derivative. -/
theorem heatFisherLogCurve_hasDerivAt
    (u : Lp ℝ 2 (normalizedChartVolume g e)) {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    let h := realMetricHeat g e t u
    let z := metricHeatWeakLaplacian g e t u
    let hg := heat_pair_mem_closedGraph g e u ht
    let hb := realMetricHeat_ae_interval g e ht.le u hu
    HasDerivAt (heatFisherLogCurve g e u)
      (-2 * (∫ p, (z p)^2 / h p ∂normalizedChartVolume g e) +
        (∫ p, z p * closedGraphGamma g e h z hg a b hb p / (h p)^2
          ∂normalizedChartVolume g e)) t := by
  dsimp only
  let μ := normalizedChartVolume g e
  let h := realMetricHeat g e t u
  let z := metricHeatWeakLaplacian g e t u
  let w := metricHeatWeakLaplacian g e (t/2) (metricHeatWeakLaplacian g e (t/2) u)
  have hg := heat_pair_mem_closedGraph g e u ht
  have hb := realMetricHeat_ae_interval g e ht.le u hu
  let G := closedGraphGamma g e h z hg a b hb
  let φ := logExtension a b
  have hφ : ContDiff ℝ ∞ φ := logExtension_contDiff ha
  have hφ0 : φ 0 = 0 := logExtension_zero ha
  obtain ⟨K, hK, hderiv, L, hL⟩ := exists_derivative_bounds φ hφ (logExtension_hasCompactSupport ha)
  have hLip : LipschitzWith ⟨K,hK⟩ φ := by
    apply lipschitzWith_of_nnNorm_deriv_le (hφ.differentiable (by simp))
    intro x
    change ‖deriv φ x‖ ≤ K
    simpa only [Real.norm_eq_abs] using hderiv x
  let C := fun s : ℝ => hLip.compLp hφ0 (realMetricHeat g e s u)
  let d := derivativeClass μ φ hφ K hderiv h
  let D := coefficientProduct μ K d (derivativeClass_bound μ φ hφ K hderiv h) z
  have hdC : HasDerivAt C D t := compLp_path_hasDerivAt μ φ hφ K hK hderiv hLip hφ0 L hL
    (fun s => realMetricHeat g e s u) z t (realMetricHeat_hasDerivAt g e u ht)
  have hd : HasDerivAt (fun s : ℝ => -inner ℝ (metricHeatWeakLaplacian g e s u) (C s))
      (-(inner ℝ z D + inner ℝ w (C t))) t :=
    ((metricHeatWeakLaplacian_hasDerivAt g e u ht).inner ℝ hdC).neg
  have cr (s : ℝ) (hs : 0 < s) : (C s : M → ℝ) =ᵐ[μ]
      (fun p => Real.log (realMetricHeat g e s u p)) := by
    filter_upwards [hLip.coeFn_compLp hφ0 (realMetricHeat g e s u),
      realMetricHeat_ae_interval g e hs.le u hu] with p hp hbound
    change hLip.compLp hφ0 (realMetricHeat g e s u) p = _
    rw [hp]
    exact (logExtension_germ ha hbound).eq_of_nhds
  have pairing_readout (v : Lp ℝ 2 μ) (s : ℝ) (hs : 0 < s) :
      inner ℝ v (C s) = ∫ p, v p * Real.log (realMetricHeat g e s u p) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cr s hs] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    change C s p * v p = _
    rw [hp, mul_comm]
  have hWC : inner ℝ w (C t) = (∫ p, (z p)^2 / h p ∂μ) -
      (∫ p, z p * G p / (h p)^2 ∂μ) :=
    (pairing_readout w t ht).trans (actual_heat_laplacian_logarithm_pairing g e u ha ht hu).2
  have dr : (d : M → ℝ) =ᵐ[μ] (fun p => (h p)⁻¹) := by
    filter_upwards [derivativeClass_readout μ φ hφ K hderiv h, hb] with p hp hbound
    rw [hp]
    exact deriv_logExtension ha hbound
  have hZD : inner ℝ z D = ∫ p, (z p)^2 / h p ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coefficientProduct_readout μ K d (derivativeClass_bound μ φ hφ K hderiv h) z,
      dr] with p hp hval
    simp only [RCLike.inner_apply, conj_trivial]
    change coefficientProduct μ K d (derivativeClass_bound μ φ hφ K hderiv h) z p * z p = _
    rw [hp, hval]
    simp only [div_eq_mul_inv]
    ring
  have hval : -(inner ℝ z D + inner ℝ w (C t)) =
      -2 * (∫ p, (z p)^2 / h p ∂μ) + (∫ p, z p * G p / (h p)^2 ∂μ) := by
    rw [hZD, hWC]
    ring
  apply (hd.congr_deriv hval).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  change -(∫ p, metricHeatWeakLaplacian g e s u p * Real.log (realMetricHeat g e s u p) ∂μ) =
    -inner ℝ (metricHeatWeakLaplacian g e s u) (C s)
  rw [pairing_readout (metricHeatWeakLaplacian g e s u) s hs]

/-- The SAME actual positive-time Fisher curve satisfies the derived Ricci
ODE inequality, with the exact factor2 and no curvature-sign assumption. -/
theorem heatFisherLogCurve_derivative_le
    (u : Lp ℝ 2 (normalizedChartVolume g e)) {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    deriv (heatFisherLogCurve g e u) t ≤
      -2 * completedRicciLowerConstant g * heatFisherLogCurve g e u t := by
  rw [(heatFisherLogCurve_hasDerivAt g e u ha ht hu).deriv,
    heatFisherLogCurve_eq_heatFisherInformation g e u a b ha hu t ht]
  exact closedGraph_fisher_dissipation_bound g e (realMetricHeat g e t u)
    (metricHeatWeakLaplacian g e t u) (heat_pair_mem_closedGraph g e u ht)
    a b ha (realMetricHeat_ae_interval g e ht.le u hu)

end NumStability.Geometry.Manifold.RiemannianHeatFisherDerivative
