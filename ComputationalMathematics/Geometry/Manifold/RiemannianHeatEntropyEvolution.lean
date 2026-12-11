import ComputationalMathematics.Analysis.SpecialFunctions.CompactEntropyExtension
import ComputationalMathematics.MeasureTheory.Function.L2IntegralTaylor
import ComputationalMathematics.Geometry.Manifold.RiemannianL2WeakHeatEquation
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatMarkov
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatMean
import ComputationalMathematics.Analysis.Probability.Herbst

/-!
# Actual entropy differentiation along positive bounded real L2 heat

Actual positivity and unit fixing preserve
the ORIGINAL bounds [a,b], with no division by b-a. A constructed compact smooth
entropy extension supplies every scalar premise of the genuine L2 integral
Taylor theorem. The actual Hilbert-time heat derivative and actual mean
preservation then give the literal entropy derivative paired with log and the
constructed weak Laplacian. Integrability of that pairing is proved.

All inputs use the same metric, normalized measure and original L2/energy
spaces. No scalar extension, derivative, domination, spatial regularity or
entropy-flow profile is supplied. The right side is NOT identified with Fisher
information: completed spatial log-chain calculus and Fisher dissipation remain
separate obligations.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold NNReal

namespace NumStability.Geometry.Manifold.RiemannianHeatEntropyEvolution

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianHeatMean
open RiemannianRealHeat RiemannianHeatMarkov RiemannianHeatEnergyRange
open RiemannianL2WeakHeatEquation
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
    Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))] with x hs hu
  rw [hs]
  change c * realUnit g e x = c
  dsimp only [RiemannianHeatMean.realUnit]
  simp only [hu, Function.const_apply, mul_one]

/-- Actual Markov positivity and genuine unit fixing preserve arbitrary real bounds, including a=b. -/
theorem realMetricHeat_ae_interval {a b t : ℝ} (ht : 0 ≤ t)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ x ∂normalizedChartVolume g e, a ≤ u x ∧ u x ≤ b) :
    ∀ᵐ x ∂normalizedChartVolume g e,
      a ≤ realMetricHeat g e t u x ∧ realMetricHeat g e t u x ≤ b := by
  have hlow : ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ (u - a • realUnit g e) x := by
    filter_upwards [hu, Lp.coeFn_sub u (a • realUnit g e), constant_readout g e a] with x hx hs hc
    rw [hs]
    change 0 ≤ u x - (a • realUnit g e) x
    rw [hc]
    linarith [hx.1]
  have hupp : ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ (b • realUnit g e - u) x := by
    filter_upwards [hu, Lp.coeFn_sub (b • realUnit g e) u, constant_readout g e b] with x hx hs hc
    rw [hs]
    change 0 ≤ (b • realUnit g e) x - u x
    rw [hc]
    linarith [hx.2]
  have hpl := realMetricHeat_nonneg g e ht (u - a • realUnit g e) hlow
  have hpu := realMetricHeat_nonneg g e ht (b • realUnit g e - u) hupp
  have hel : realMetricHeat g e t (u - a • realUnit g e) =
      realMetricHeat g e t u - a • realUnit g e := by
    rw [map_sub, map_smul, realMetricHeat_unit g e ht]
  have heu : realMetricHeat g e t (b • realUnit g e - u) =
      b • realUnit g e - realMetricHeat g e t u := by
    rw [map_sub, map_smul, realMetricHeat_unit g e ht]
  filter_upwards [hpl, hpu, Lp.coeFn_sub (realMetricHeat g e t u) (a • realUnit g e),
    Lp.coeFn_sub (b • realUnit g e) (realMetricHeat g e t u),
    constant_readout g e a, constant_readout g e b] with x hl hr hsl hsr ha hb
  rw [hel, hsl] at hl
  rw [heu, hsr] at hr
  change 0 ≤ realMetricHeat g e t u x - (a • realUnit g e) x at hl
  change 0 ≤ (b • realUnit g e) x - realMetricHeat g e t u x at hr
  rw [ha] at hl
  rw [hb] at hr
  constructor <;> linarith

omit [T2Space M] in
private theorem inner_unit_integral (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    inner ℝ (realUnit g e) u = ∫ x, u x ∂normalizedChartVolume g e := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))] with x hx
  change u x * realUnit g e x = u x
  dsimp only [RiemannianHeatMean.realUnit]
  simp only [hx, Function.const_apply, mul_one]

/-- Genuine mean preservation and actual Hilbert-time differentiation give zero weak-Laplacian mean. -/
theorem metricHeatWeakLaplacian_integral_zero (u : Lp ℝ 2 (normalizedChartVolume g e))
    {t : ℝ} (ht : 0 < t) :
    (∫ x, metricHeatWeakLaplacian g e t u x ∂normalizedChartVolume g e) = 0 := by
  have hd := (innerSL ℝ (realUnit g e)).hasFDerivAt.comp_hasDerivAt t
    (RiemannianL2WeakHeatEquation.realMetricHeat_hasDerivAt g e u ht)
  change HasDerivAt (fun s : ℝ => inner ℝ (realUnit g e) (realMetricHeat g e s u))
    (inner ℝ (realUnit g e) (metricHeatWeakLaplacian g e t u)) t at hd
  have hf : (fun s : ℝ => inner ℝ (realUnit g e) (realMetricHeat g e s u)) =
      (fun s : ℝ => ∫ x, realMetricHeat g e s u x ∂normalizedChartVolume g e) :=
    funext fun s => inner_unit_integral g e _
  rw [hf, inner_unit_integral] at hd
  have he : (fun s : ℝ => ∫ x, realMetricHeat g e s u x ∂normalizedChartVolume g e) =ᶠ[𝓝 t]
      fun _ : ℝ => ∫ x, u x ∂normalizedChartVolume g e := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact realMetricHeat_integral g e hs.le u
  exact hd.unique ((hasDerivAt_const t (∫ x, u x ∂normalizedChartVolume g e)).congr_of_eventuallyEq he)

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem coefficient_readout (F' : ℝ → ℝ) (K : ℝ≥0) (hLip : LipschitzWith K F')
    (hz : F' 0 = 0) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    (L2IntegralTaylor.derivativeCoefficient (normalizedChartVolume g e) F' K hLip hz u : M → ℝ) =ᵐ[
      normalizedChartVolume g e] fun x => F' (u x) :=
  (hLip.comp_memLp hz (Lp.memLp u)).coeFn_toLp

/-- Actual scalar-L2 calculus and derived heat bounds prove integrability of the literal log pairing. -/
theorem log_heat_mul_weakLaplacian_integrable {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ x ∂normalizedChartVolume g e, a ≤ u x ∧ u x ≤ b) :
    Integrable (fun x => Real.log (realMetricHeat g e t u x) * metricHeatWeakLaplacian g e t u x)
      (normalizedChartVolume g e) := by
  obtain ⟨K, hLip⟩ := exists_lipschitz_deriv_entropyExtension (b := b) ha
  have hz := (entropyExtension_zero_and_deriv_zero (b := b) ha).2
  let C := L2IntegralTaylor.derivativeCoefficient (normalizedChartVolume g e)
    (deriv (entropyExtension a b)) K hLip hz (realMetricHeat g e t u)
  have hc : (C : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun x => deriv (entropyExtension a b) (realMetricHeat g e t u x) :=
    coefficient_readout g e _ K hLip hz _
  have hi := L2.integrable_inner (𝕜 := ℝ) C (metricHeatWeakLaplacian g e t u)
  change Integrable (fun x => metricHeatWeakLaplacian g e t u x * C x) (normalizedChartVolume g e) at hi
  have hw := l2_integrable (normalizedChartVolume g e) (metricHeatWeakLaplacian g e t u)
  apply (hi.sub hw).congr
  filter_upwards [hc, realMetricHeat_ae_interval g e ht.le u hu] with x hx hbound
  change metricHeatWeakLaplacian g e t u x * C x - metricHeatWeakLaplacian g e t u x = _
  rw [hx, deriv_entropyExtension_eq ha hbound]
  ring

/-- The literal actual entropy has its honest log/weak-Laplacian derivative, with no Fisher identification. -/
theorem realMetricHeat_entropy_hasDerivAt {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ x ∂normalizedChartVolume g e, a ≤ u x ∧ u x ≤ b) :
    HasDerivAt (fun s : ℝ => NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
      (realMetricHeat g e s u : M → ℝ))
      (∫ x, Real.log (realMetricHeat g e t u x) * metricHeatWeakLaplacian g e t u x
        ∂normalizedChartVolume g e) t := by
  let F := entropyExtension a b
  have hF : ContDiff ℝ ∞ F := entropyExtension_contDiff ha
  have hz : F 0 = 0 ∧ deriv F 0 = 0 := entropyExtension_zero_and_deriv_zero ha
  obtain ⟨K, hLip⟩ := exists_lipschitz_deriv_entropyExtension (b := b) ha
  have hD : ∀ x, HasDerivAt F (deriv F x) x :=
    fun x => (hF.differentiable (by simp) x).hasDerivAt
  have hd := (L2IntegralTaylor.hasFDerivAt_functional (normalizedChartVolume g e) F (deriv F)
    K hz.1 hz.2 hD hLip (realMetricHeat g e t u)).comp_hasDerivAt t
      (RiemannianL2WeakHeatEquation.realMetricHeat_hasDerivAt g e u ht)
  change HasDerivAt (fun s : ℝ => L2IntegralTaylor.functional (normalizedChartVolume g e) F
      (realMetricHeat g e s u))
    (L2IntegralTaylor.functionalDerivative (normalizedChartVolume g e) (deriv F) K hLip hz.2
      (realMetricHeat g e t u) (metricHeatWeakLaplacian g e t u)) t at hd
  rw [L2IntegralTaylor.functionalDerivative_apply] at hd
  have hlog := log_heat_mul_weakLaplacian_integrable g e ha ht u hu
  have hw := l2_integrable (normalizedChartVolume g e) (metricHeatWeakLaplacian g e t u)
  have hv : (∫ x, deriv F (realMetricHeat g e t u x) * metricHeatWeakLaplacian g e t u x
        ∂normalizedChartVolume g e) =
      ∫ x, Real.log (realMetricHeat g e t u x) * metricHeatWeakLaplacian g e t u x
        ∂normalizedChartVolume g e := by
    calc
      _ = ∫ x, metricHeatWeakLaplacian g e t u x +
          Real.log (realMetricHeat g e t u x) * metricHeatWeakLaplacian g e t u x
            ∂normalizedChartVolume g e := by
        apply integral_congr_ae
        filter_upwards [realMetricHeat_ae_interval g e ht.le u hu] with x hx
        change deriv (entropyExtension a b) (realMetricHeat g e t u x) * _ = _
        rw [deriv_entropyExtension_eq ha hx]
        ring
      _ = (∫ x, metricHeatWeakLaplacian g e t u x ∂normalizedChartVolume g e) +
          (∫ x, Real.log (realMetricHeat g e t u x) * metricHeatWeakLaplacian g e t u x
            ∂normalizedChartVolume g e) := integral_add hw hlog
      _ = _ := by rw [metricHeatWeakLaplacian_integral_zero g e u ht, zero_add]
  have he : (fun s : ℝ => NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
      (realMetricHeat g e s u : M → ℝ)) =ᶠ[𝓝 t]
      fun s : ℝ => L2IntegralTaylor.functional (normalizedChartVolume g e) F (realMetricHeat g e s u) -
        (∫ x, u x ∂normalizedChartVolume g e) * Real.log (∫ x, u x ∂normalizedChartVolume g e) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hval : (∫ x, F (realMetricHeat g e s u x) ∂normalizedChartVolume g e) =
        ∫ x, realMetricHeat g e s u x * Real.log (realMetricHeat g e s u x)
          ∂normalizedChartVolume g e := by
      apply integral_congr_ae
      filter_upwards [realMetricHeat_ae_interval g e hs.le u hu] with x hx
      exact entropyExtension_eq_mul_log ha hx
    unfold NumStability.Probability.Herbst.entropy
    rw [← hval, realMetricHeat_integral g e hs.le u]
    rfl
  exact ((hd.congr_deriv hv).sub_const
    ((∫ x, u x ∂normalizedChartVolume g e) * Real.log (∫ x, u x ∂normalizedChartVolume g e))).congr_of_eventuallyEq he

end NumStability.Geometry.Manifold.RiemannianHeatEntropyEvolution
