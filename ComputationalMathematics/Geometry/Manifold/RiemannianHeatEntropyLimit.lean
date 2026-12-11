import ComputationalMathematics.Geometry.Manifold.RiemannianHeatStationaryProjection
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEntropyEvolution
import ComputationalMathematics.MeasureTheory.Function.LpOrderIntervalClosed

/-!
# Actual positive bounded heat entropy converges to stationary-projection entropy

Actual Markov/unit bounds and the actual
closed L2 order interval give the SAME bounds to the actual stationary
projection by its proved strong heat limit. Actual unit-inner continuity and
actual heat mean preservation identify its actual integral. The literal
compact entropy extension supplies every hypothesis of the actual L2 integral
Taylor functional; continuity of that genuine functional gives the entropy
limit without pointwise convergence, a supplied domination profile or spatial
smoothing. Literal entropy-density integrability is derived as well.

The limit is the entropy of the actual stationary projection. It is NOT yet
identified with zero or the mean constant; completed-kernel rigidity is the
separate genuine geometric obligation. No ergodicity, operator graph-core,
curvature decay or entropy-at-infinity callback is supplied. Original norms,
actual normalized measure and all finite endpoints including zero are retained,
including singleton positive intervals a=b.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianHeatEntropyLimit

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianRealHeat RiemannianHeatMean RiemannianHeatEntropyEvolution
open RiemannianHeatStationaryProjection
open NumStability.MeasureTheory.Function
open NumStability.Analysis.SpecialFunctions.CompactEntropyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

omit [T2Space M] in
private theorem constant_readout (c : ℝ) :
    ((c • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) : M → ℝ) =ᵐ[
      normalizedChartVolume g e] fun _ => c := by
  filter_upwards [Lp.coeFn_smul c (realUnit g e),
    Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))] with p hs hu
  rw [hs]
  change c * realUnit g e p = c
  dsimp only [RiemannianHeatMean.realUnit]
  simp only [hu, Function.const_apply, mul_one]

/-- Actual Markov bounds and the actual strong limit place the actual stationary projection in the SAME AE interval. -/
theorem stationaryProjection_ae_interval {a b : ℝ}
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, a ≤ u p ∧ u p ≤ b) :
    ∀ᵐ p ∂normalizedChartVolume g e, a ≤ stationaryProjection g e u p ∧
      stationaryProjection g e u p ≤ b := by
  let A : Lp ℝ 2 (normalizedChartVolume g e) := a • realUnit g e
  let B : Lp ℝ 2 (normalizedChartVolume g e) := (b - a) • realUnit g e
  have hb : ∀ t : ℝ≥0, ∀ᵐ p ∂normalizedChartVolume g e,
      0 ≤ (realMetricHeat g e t u - A) p ∧ (realMetricHeat g e t u - A) p ≤ B p := by
    intro t
    filter_upwards [realMetricHeat_ae_interval g e t.property u hu,
      Lp.coeFn_sub (realMetricHeat g e t u) A, constant_readout g e a,
      constant_readout g e (b - a)] with p hp hs hA hB
    rw [hs]
    change 0 ≤ realMetricHeat g e t u p - (a • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) p ∧
      realMetricHeat g e t u p - (a • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) p ≤
        ((b - a) • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) p
    rw [hA, hB]
    have hlo : a ≤ realMetricHeat g e (t : ℝ) u p := hp.1
    have hhi : realMetricHeat g e (t : ℝ) u p ≤ b := hp.2
    exact ⟨sub_nonneg.mpr hlo, sub_le_sub_right hhi a⟩
  have hlim := (realMetricHeat_tendsto_stationaryProjection g e u).sub_const A
  have hp := LpOrderIntervalClosed.aeInterval_of_tendsto B (Eventually.of_forall hb) hlim
  filter_upwards [hp, Lp.coeFn_sub (stationaryProjection g e u) A,
    constant_readout g e a, constant_readout g e (b - a)] with p hp hs hA hB
  rw [hs] at hp
  change 0 ≤ stationaryProjection g e u p - (a • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) p ∧
    stationaryProjection g e u p - (a • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) p ≤
      ((b - a) • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) p at hp
  rw [hA, hB] at hp
  exact ⟨sub_nonneg.mp hp.1, (sub_le_sub_iff_right a).mp hp.2⟩

omit [T2Space M] in
private theorem inner_unit_integral (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    inner ℝ (realUnit g e) u = ∫ p, u p ∂normalizedChartVolume g e := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))] with p hp
  change u p * realUnit g e p = u p
  dsimp only [RiemannianHeatMean.realUnit]
  simp only [hp, Function.const_apply, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Actual heat mean preservation and genuine L2 continuity identify the actual stationary projection mean. -/
theorem integral_stationaryProjection (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    (∫ p, stationaryProjection g e u p ∂normalizedChartVolume g e) =
      ∫ p, u p ∂normalizedChartVolume g e := by
  have hlim := ((innerSL ℝ (realUnit g e)).continuous.tendsto (stationaryProjection g e u)).comp
    (realMetricHeat_tendsto_stationaryProjection g e u)
  have he : ∀ t : ℝ≥0, inner ℝ (realUnit g e) (realMetricHeat g e t u) =
      ∫ p, u p ∂normalizedChartVolume g e := by
    intro t
    rw [inner_unit_integral]
    exact realMetricHeat_integral g e t.property u
  have hc : Tendsto (fun _ : ℝ≥0 => ∫ p, u p ∂normalizedChartVolume g e) atTop
      (𝓝 (inner ℝ (realUnit g e) (stationaryProjection g e u))) :=
    hlim.congr' (Eventually.of_forall he)
  have hi := tendsto_nhds_unique hc (tendsto_const_nhds (x := ∫ p, u p ∂normalizedChartVolume g e))
  rw [inner_unit_integral] at hi
  exact hi

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
/-- Actual compact scalar extension and genuine L2 Taylor growth derive integrability of the literal entropy density. -/
theorem entropy_density_integrable {a b : ℝ} (ha : 0 < a)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, a ≤ u p ∧ u p ≤ b) :
    Integrable (fun p => u p * Real.log (u p)) (normalizedChartVolume g e) := by
  let F := entropyExtension a b
  have hF : ContDiff ℝ ∞ F := entropyExtension_contDiff ha
  have hz := entropyExtension_zero_and_deriv_zero (b := b) ha
  obtain ⟨K, hLip⟩ := exists_lipschitz_deriv_entropyExtension (b := b) ha
  have hD : ∀ x, HasDerivAt F (deriv F x) x :=
    fun x => (hF.differentiable (by simp) x).hasDerivAt
  have hi := L2IntegralTaylor.integrable_comp (normalizedChartVolume g e) F (deriv F)
    K hz.1 hz.2 hD hLip u
  apply hi.congr
  filter_upwards [hu] with p hp
  exact entropyExtension_eq_mul_log ha hp

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem entropy_eq_extension {a b : ℝ} (ha : 0 < a)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, a ≤ u p ∧ u p ≤ b) :
    NumStability.Probability.Herbst.entropy (normalizedChartVolume g e) (u : M → ℝ) =
      L2IntegralTaylor.functional (normalizedChartVolume g e) (entropyExtension a b) u -
        (∫ p, u p ∂normalizedChartVolume g e) * Real.log (∫ p, u p ∂normalizedChartVolume g e) := by
  have hv : L2IntegralTaylor.functional (normalizedChartVolume g e) (entropyExtension a b) u =
      ∫ p, u p * Real.log (u p) ∂normalizedChartVolume g e := by
    change (∫ p, entropyExtension a b (u p) ∂normalizedChartVolume g e) = _
    apply integral_congr_ae
    filter_upwards [hu] with p hp
    exact entropyExtension_eq_mul_log ha hp
  unfold NumStability.Probability.Herbst.entropy
  rw [hv]

set_option backward.isDefEq.respectTransparency false in
/-- Actual positive bounded heat entropy converges to entropy of the actual stationary projection; no mean-constant identification is assumed. -/
theorem realMetricHeat_entropy_tendsto_stationaryProjection {a b : ℝ} (ha : 0 < a)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, a ≤ u p ∧ u p ≤ b) :
    Tendsto (fun t : ℝ≥0 => NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
      (realMetricHeat g e t u : M → ℝ)) atTop
      (𝓝 (NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
        (stationaryProjection g e u : M → ℝ))) := by
  let F := entropyExtension a b
  have hF : ContDiff ℝ ∞ F := entropyExtension_contDiff ha
  have hz := entropyExtension_zero_and_deriv_zero (b := b) ha
  obtain ⟨K, hLip⟩ := exists_lipschitz_deriv_entropyExtension (b := b) ha
  have hD : ∀ x, HasDerivAt F (deriv F x) x :=
    fun x => (hF.differentiable (by simp) x).hasDerivAt
  have hc := (L2IntegralTaylor.hasFDerivAt_functional (normalizedChartVolume g e) F (deriv F)
    K hz.1 hz.2 hD hLip (stationaryProjection g e u)).continuousAt.tendsto
  have hlim := hc.comp (realMetricHeat_tendsto_stationaryProjection g e u)
  let m : ℝ := ∫ p, u p ∂normalizedChartVolume g e
  have htval : ∀ t : ℝ≥0, NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
      (realMetricHeat g e t u : M → ℝ) =
      L2IntegralTaylor.functional (normalizedChartVolume g e) F (realMetricHeat g e t u) - m * Real.log m := by
    intro t
    have he : NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
        (realMetricHeat g e (t : ℝ) u : M → ℝ) =
        L2IntegralTaylor.functional (normalizedChartVolume g e) F (realMetricHeat g e (t : ℝ) u) -
          (∫ p, realMetricHeat g e (t : ℝ) u p ∂normalizedChartVolume g e) *
            Real.log (∫ p, realMetricHeat g e (t : ℝ) u p ∂normalizedChartVolume g e) :=
      entropy_eq_extension g e ha _ (realMetricHeat_ae_interval g e t.property u hu)
    have hm : (∫ p, realMetricHeat g e (t : ℝ) u p ∂normalizedChartVolume g e) = m :=
      realMetricHeat_integral g e t.property u
    exact he.trans (congrArg (fun r : ℝ =>
      L2IntegralTaylor.functional (normalizedChartVolume g e) F (realMetricHeat g e (t : ℝ) u) -
        r * Real.log r) hm)
  have hpval : NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
      (stationaryProjection g e u : M → ℝ) =
      L2IntegralTaylor.functional (normalizedChartVolume g e) F (stationaryProjection g e u) - m * Real.log m := by
    rw [entropy_eq_extension g e ha _ (stationaryProjection_ae_interval g e u hu), integral_stationaryProjection]
  rw [hpval]
  have hs := hlim.sub_const (m * Real.log m)
  exact hs.congr' (Eventually.of_forall fun t => (htval t).symm)

end NumStability.Geometry.Manifold.RiemannianHeatEntropyLimit
