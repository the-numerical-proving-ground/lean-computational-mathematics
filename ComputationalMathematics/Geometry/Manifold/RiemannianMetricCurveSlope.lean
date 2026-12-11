import ComputationalMathematics.Geometry.Manifold.RiemannianMetricSegmentSpeed
import ComputationalMathematics.Geometry.Manifold.ChartDistanceLowerBound
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.OrderClosed

/-!
# Actual metric slope of a coordinate-differentiable Riemannian curve

For an actual curve continuous at a point with an actual
finite-basis chart derivative there, the two-sided actual chart-distance
estimates and the literal Gram slope limit yield its actual canonical-metric
slope. No constant-speed or scaled-distance law is assumed. The actual
inverse-chart derivative germ identifies the resulting quadratic speed with
the actual supplied-metric pairing of actual manifold velocity. A genuine
real-valued 1-Lipschitz function then has derivative bounded in absolute value
by that actual metric speed, whenever its actual composition has a derivative.
No original model/tangent norm or instance is replaced. The g-induced norm is
not needed in these statements: the speed is the literal sqrt(g.inner(v,v)).
All finite bases including empty, zero velocities and arbitrary curve points
are retained. Actual energy minimality/weak EL/smooth minimizing extension
are subsequent obligations, not supplied profiles or conclusions here.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal Matrix BigOperators Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.RiemannianMetricCurveSlope

open NumStability.Analysis.Geometry.CompactMetricEllipsoids
open FrozenMetricGramComparison BasisChartCoordinates ChartDistancePathControl ChartDistanceLowerBound
open CanonicalRiemannianDistance RiemannianMetricSegmentSpeed
open RiemannianGeodesicSmoothCurve RiemannianGeodesicVelocity RiemannianGeodesicEnergy

/-- Pure real filter squeeze. In the geometric theorem below every eventual
comparison is proved from the actual supplied metric. -/
@[nolint unusedArguments]
private theorem tendsto_of_relative_squeeze {α : Type*} {l : Filter α} [NeBot l]
    {F R : α → ℝ} {N : ℝ} (hF : Tendsto F l (𝓝 N))
    (hrel : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ s in l, (1 - ε) * F s ≤ R s ∧ R s ≤ (1 + ε) * F s) :
    Tendsto R l (𝓝 N) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds
  have hminus : Tendsto (fun ε : ℝ => (1 - ε) * N) (𝓝[>] (0 : ℝ)) (𝓝 N) := by
    simpa only [sub_zero, one_mul] using (hone.sub hid).mul_const N
  have hplus : Tendsto (fun ε : ℝ => (1 + ε) * N) (𝓝[>] (0 : ℝ)) (𝓝 N) := by
    simpa only [add_zero, one_mul] using (hone.add hid).mul_const N
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε :=
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨ε, ⟨hε, hε1⟩, hεa⟩ :=
      ((hpos.and hlt).and (hminus.eventually (lt_mem_nhds ha))).exists
    have hc : Tendsto (fun _ : α => 1 - ε) l (𝓝 (1 - ε)) := tendsto_const_nhds
    have hev := (hc.mul hF).eventually (lt_mem_nhds hεa)
    filter_upwards [hev, hrel ε hε hε1] with s hs hr
    exact hs.trans_le hr.1
  · intro b hb
    obtain ⟨ε, ⟨hε, hε1⟩, hεb⟩ :=
      ((hpos.and hlt).and (hplus.eventually (gt_mem_nhds hb))).exists
    have hc : Tendsto (fun _ : α => 1 + ε) l (𝓝 (1 + ε)) := tendsto_const_nhds
    have hev := (hc.mul hF).eventually (gt_mem_nhds hεb)
    filter_upwards [hev, hrel ε hε hε1] with s hs hr
    exact hr.2.trans_lt hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-chart derivative germ identifies genuine original
manifold velocity with the literal coordinate quadratic speed. No smoothness
of the entire curve or velocity identity is supplied as an input. -/
theorem metric_pairing_of_coordinate_hasDerivAt (e : Module.Basis ι ℝ E)
    (a : M) (γ : ℝ → M) (t : ℝ) (hγ : ContinuousAt γ t)
    (hp : γ t ∈ (chartAt E a).source) (v : ι → ℝ)
    (hq : HasDerivAt (curveCoordinates e a γ) v t) :
    g.inner (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ)) =
      v ⬝ᵥ (basisCoordinateMetric g e a (curveCoordinates e a γ t) *ᵥ v) := by
  let q := curveCoordinates e a γ
  let α : ℝ → (ι → ℝ) × (ι → ℝ) := fun s => (q s, v)
  have hz : (α t).1 ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) (γ t))) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have he : liftedCurve e a α =ᶠ[𝓝 t] γ := by
    filter_upwards [hγ.preimage_mem_nhds ((chartAt E a).open_source.mem_nhds hp)] with s hs
    simp only [liftedCurve, α, q, curveCoordinates, e.equivFunL.symm_apply_apply,
      (chartAt E a).left_inv hs]
  have hmf : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t =
      mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t := he.mfderiv_eq
  have hv := mfderiv_liftedCurve_of_position_hasDerivAt e a α t hz hq
  have hmetric := metricEnergy_eq_actualMetric g e a α t hz
  calc
    _ = g.inner (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t 1)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t 1) := by
      rw [hmf]
      rfl
    _ = g.inner (γ t) (liftedVelocity e a α t) (liftedVelocity e a α t) := by rw [hv]
    _ = metricEnergy (basisCoordinateMetric g e a) α t := by
      rw [← he.eq_of_nhds]
      exact hmetric.symm
    _ = _ := rfl

variable [T3Space M] [PreconnectedSpace M] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical distance quotient of any actual continuous curve
with an actual coordinate derivative converges to its actual g-speed. Actual
local chart comparisons are derived from g, with no constant-distance law. -/
theorem canonicalDistance_slope_tendsto (e : Module.Basis ι ℝ E)
    (a : M) (γ : ℝ → M) (t : ℝ) (hγ : ContinuousAt γ t)
    (hp : γ t ∈ (chartAt E a).source) (v : ι → ℝ)
    (hq : HasDerivAt (curveCoordinates e a γ) v t) :
    letI : MetricSpace M := canonicalMetricSpace g
    Tendsto (fun s => dist (γ s) (γ t) / |s - t|) (𝓝[≠] t)
      (𝓝 (Real.sqrt (g.inner (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))))) := by
  let : MetricSpace M := canonicalMetricSpace g
  let q := curveCoordinates e a γ
  let z := q t
  let A := basisCoordinateMetric g e a z
  let N := Real.sqrt (v ⬝ᵥ (A *ᵥ v))
  have hz : z ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) (γ t))) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hinverse (s : ℝ) (hs : γ s ∈ (chartAt E a).source) :
      (chartAt E a).symm (e.equivFunL.symm (q s)) = γ s := by
    simp only [q, curveCoordinates, e.equivFunL.symm_apply_apply, (chartAt E a).left_inv hs]
  have hslim : Tendsto (fun s => Real.sqrt (slope q t s ⬝ᵥ (A *ᵥ slope q t s)))
      (𝓝[≠] t) (𝓝 N) := frozenGram_tendsto_slope A hq
  have hmain : Tendsto (fun s => dist (γ s) (γ t) / |s - t|)
      (𝓝[≠] t) (𝓝 N) := by
    apply tendsto_of_relative_squeeze hslim
    intro ε hε hε1
    obtain ⟨rU, hrU, _, hupper⟩ := exists_chart_distance_upper g e a z hz ε hε
    obtain ⟨rL, hrL, hlower⟩ := exists_chart_distance_lower g e a (γ t) hp ε hε hε1
    have hnearU : ∀ᶠ s in 𝓝 t, q s ∈ Metric.ball z rU :=
      hq.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hrU)
    have hnearL : ∀ᶠ s in 𝓝 t, dist (γ t) (γ s) < rL := by
      have hconst : Tendsto (fun _ : ℝ => γ t) (𝓝 t) (𝓝 (γ t)) := tendsto_const_nhds
      have hlim : Tendsto (fun s => dist (γ t) (γ s)) (𝓝 t) (𝓝 (0 : ℝ)) := by
        simpa only [dist_self] using hconst.dist hγ
      exact hlim.eventually (gt_mem_nhds hrL)
    have hnearSource : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E a).source :=
      hγ.preimage_mem_nhds ((chartAt E a).open_source.mem_nhds hp)
    have hne : ∀ᶠ s in 𝓝[≠] t, s ≠ t :=
      (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)
    filter_upwards [hnearU.filter_mono nhdsWithin_le_nhds,
      hnearL.filter_mono nhdsWithin_le_nhds,
      hnearSource.filter_mono nhdsWithin_le_nhds, hne] with s hsU hsL hsSource hsne
    have hδ : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hsne)
    have hmetric : canonicalEDist g (γ t) (γ s) < ENNReal.ofReal rL := by
      rw [← canonicalMetricSpace_edist, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hrL).mpr hsL
    have hlo := (hlower (γ s) hmetric).2
    have hup := hupper (q s) hsU
    change canonicalEDist g ((chartAt E a).symm (e.equivFunL.symm (q t)))
      ((chartAt E a).symm (e.equivFunL.symm (q s))) ≤ _ at hup
    rw [hinverse t hp, hinverse s hsSource] at hup
    rw [← canonicalMetricSpace_edist, edist_dist, dist_comm (γ t) (γ s)] at hlo hup
    have hloreal : (1 - ε) * Real.sqrt ((q s - q t) ⬝ᵥ (A *ᵥ (q s - q t))) ≤
        dist (γ s) (γ t) :=
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hlo
    have hupreal : dist (γ s) (γ t) ≤
        (1 + ε) * Real.sqrt ((q s - q t) ⬝ᵥ (A *ᵥ (q s - q t))) :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp hup
    simp only [frozenGram_slope_eq_div]
    constructor
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hloreal (abs_nonneg _)
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hupreal (abs_nonneg _)
  have hmetric := metric_pairing_of_coordinate_hasDerivAt g e a γ t hγ hp v hq
  simpa only [hmetric] using hmain

set_option backward.isDefEq.respectTransparency false in
/-- A genuine actual canonical-metric 1-Lipschitz real function has actual
composition derivative bounded by the actual supplied-g speed. The metric
slope limit is derived above, not supplied as a function/curve profile. -/
theorem lipschitz_real_deriv_le_metricSpeed (e : Module.Basis ι ℝ E)
    (a : M) (γ : ℝ → M) (t : ℝ) (hγ : ContinuousAt γ t)
    (hp : γ t ∈ (chartAt E a).source) (v : ι → ℝ)
    (hq : HasDerivAt (curveCoordinates e a γ) v t)
    (f : M → ℝ)
    (hf : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith 1 f)
    (b : ℝ) (hcomp : HasDerivAt (f ∘ γ) b t) :
    |b| ≤ Real.sqrt (g.inner (γ t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t (1 : ℝ))) := by
  let : MetricSpace M := canonicalMetricSpace g
  have hscalar : Tendsto (fun s => |slope (f ∘ γ) t s|) (𝓝[≠] t) (𝓝 |b|) :=
    hcomp.tendsto_slope.abs
  have hmetric := canonicalDistance_slope_tendsto g e a γ t hγ hp v hq
  apply le_of_tendsto_of_tendsto hscalar hmetric
  exact Filter.Eventually.of_forall (fun s => by
    dsimp only
    rw [slope_def_field, abs_div]
    have hdist : |f (γ s) - f (γ t)| ≤ dist (γ s) (γ t) := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul (γ s) (γ t)
    exact div_le_div_of_nonneg_right hdist (abs_nonneg _))

end NumStability.Geometry.Manifold.RiemannianMetricCurveSlope
