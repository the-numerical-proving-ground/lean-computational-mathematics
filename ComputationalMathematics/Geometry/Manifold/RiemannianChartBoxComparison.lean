import ComputationalMathematics.Geometry.Manifold.FiniteBoxGradientEstimate
import ComputationalMathematics.Geometry.Manifold.BasisChartDifferentialTransport
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothFieldHilbert
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Actual local chart data for the finite-box gradient estimate

Four local estimates relate actual metric gradient energy, basis-coordinate
partials, chart density bounds and finite-box oscillation. The constructions
use the original finite-dimensional manifold model and its actual metric.

Actual g-duality and positivity bound each ordinary basis-coordinate partial
by actual metric gradient energy times an actual coordinate-frame diagonal.
Actual metric and density continuity give ONE fixed neighborhood and uniform
positive constants, independent of the smooth scalar input. An actual smooth
bump supported inside the chart target gives a genuine GLOBAL smooth extension
of every coordinate composite, agreeing with its true derivative on a smaller
closed ball. No coordinate extension/Poincare/kernel/density profile is an input.
All original finite E/Pi/tangent norms, the actual unoriented square-root-det
metric density, empty coordinates and nonorientable geometry are retained.
The actual box-estimate specialization is exposed only with ordinary box
containment; global/completed kernel rigidity remains a later obligation.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace NumStability.Geometry.Manifold.RiemannianChartBoxComparison

open BasisChartCoordinates BasisChartDifferentialTransport ChartTangentFieldTransport
open ChartGramTransition MetricChartDensity FiniteModelRiemannianGradient
open RiemannianSmoothFieldHilbert FiniteBoxGradientEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The actual unoriented density in the original finite-basis chart. -/
def basisDensity (e : Module.Basis (Fin n) ℝ E) (a : M) (z : Fin n → ℝ) : ℝ :=
  metricChartDensity g e a (basisInverseChart e a z)

/-- Actual metric gradient energy evaluated at the actual inverse-chart point. -/
def coordinateEnergy (e : Module.Basis (Fin n) ℝ E) (a : M) (f : M → ℝ)
    (z : Fin n → ℝ) : ℝ :=
  let p := basisInverseChart e a z
  g.inner p (globalGradient g f p) (globalGradient g f p)

set_option backward.isDefEq.respectTransparency false in
/-- The SAME actual metric as an algebraic bilinear map. This merely forgets
continuity, as in the existing MetricChartDensity proof; no norm is changed. -/
private def metricBilinear (p : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
private theorem metric_nonneg (p : M) (v : E) : 0 ≤ g.inner p v v := by
  change (0 : ℝ) ≤ metricBilinear g p v v
  by_cases hv : v = 0
  · simpa only [hv, map_zero] using (le_refl (0 : ℝ))
  · exact (g.pos p v hv).le

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
private theorem metric_cauchy_sq (p : M) (u v : E) :
    (g.inner p u v) ^ 2 ≤ g.inner p u u * g.inner p v v := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := metricBilinear g p
  change (B u v) ^ 2 ≤ B u u * B v v
  by_cases hv : v = 0
  · simpa only [hv, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (le_refl (0 : ℝ))
  have hc : 0 < B v v := g.pos p v hv
  let t := B u v / B v v
  have ht : t * B v v = B u v := div_mul_cancel₀ _ hc.ne'
  have hq := metric_nonneg g p (u - t • v)
  change (0 : ℝ) ≤ B (u - t • v) (u - t • v) at hq
  have hsym : B v u = B u v := g.symm p v u
  simp only [map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hsym] at hq
  have hs := mul_nonneg hq hc.le
  rw [← ht] at hs ⊢
  nlinarith only [hs]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
private theorem coordinate_raw_contDiffOn (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (basisCoordinateFunction e a f) (basisChartTarget e a) := by
  have he : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  have hi : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ (basisInverseChart e a)
      (basisChartTarget e a) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp he (fun _ hz => hz)
  exact (hf.comp_contMDiffOn hi).contDiffOn

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
private theorem density_contDiffOn (e : Module.Basis (Fin n) ℝ E) (a : M) :
    ContDiffOn ℝ ∞ (basisDensity g e a) (basisChartTarget e a) := by
  have hd : ContMDiffOn (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (metricChartDensity g e a)
      (chartAt E a).source := fun p hp =>
    (metricChartDensity_contMDiffAt g e a p hp).contMDiffWithinAt
  have he : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  have hi : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ (basisInverseChart e a)
      (basisChartTarget e a) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp he (fun _ hz => hz)
  exact (hd.comp hi (fun z hz => (chartAt E a).map_target hz)).contDiffOn

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
private theorem metric_entry_contDiffOn (e : Module.Basis (Fin n) ℝ E) (a : M)
    (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => basisCoordinateMetric g e a z i j) (basisChartTarget e a) := by
  have hm := metricChartGram_entry_contMDiffOn g e a i j
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (chartAt E a).symm (chartAt E a).target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  have he : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  exact (hm.comp (hi.comp he (fun z hz => hz))
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

set_option backward.isDefEq.respectTransparency false in
/-- Actual coordinate-frame duality yields the sharp pointwise partial-energy
bound. No replacement model/tangent inner product or norm is installed. -/
theorem coordinate_partial_sq_le_metric (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f)
    (z : Fin n → ℝ) (hz : z ∈ basisChartTarget e a) (i : Fin n) :
    (coordinatePartial (basisCoordinateFunction e a f) i z) ^ 2 ≤
      coordinateEnergy g e a f z * basisCoordinateMetric g e a z i i := by
  let p := basisInverseChart e a z
  let v : E := inverseChartDerivative (E := E) a p (e i)
  have hp : p ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hcoord : e.equivFunL ((chartAt E a) p) = z := by
    simp only [p, basisInverseChart, Function.comp_apply,
      (chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]
  have hr : basisReadout e a p v = Pi.single i (1 : ℝ) := by
    change e.equivFunL (chartReadout (E := E) a p
      (inverseChartDerivative (E := E) a p (e i))) = _
    rw [chartReadout_inverseChartDerivative a p hp]
    ext j
    change e.repr (e i) j = (Pi.single i (1 : ℝ) : Fin n → ℝ) j
    simpa only [Pi.single_apply, eq_comm] using e.repr_self_apply i j
  have hD := basisCoordinateFunction_fderiv_apply e a p hp f
    ((hf p).mdifferentiableAt (by simp)) v
  rw [hcoord, hr] at hD
  have hdual := globalGradient_pairing g f p ((hf p).mdifferentiableAt (by simp)) v
  have hpartial : coordinatePartial (basisCoordinateFunction e a f) i z =
      g.inner p (globalGradient g f p) v := hD.trans hdual.symm
  have hvv : g.inner p v v = basisCoordinateMetric g e a z i i := rfl
  rw [hpartial, ← hvv]
  exact metric_cauchy_sq g p (globalGradient g f p) v

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- The actual smooth metric and positive actual density give ONE fixed small
chart neighborhood and constants, independent of every later smooth input.
No compactness/positivity profile is assumed; the closed ball is compact in
its ORIGINAL finite Pi norm, including the empty coordinate space. -/
theorem exists_local_metric_density_bounds (e : Module.Basis (Fin n) ℝ E) (a : M)
    (z₀ : Fin n → ℝ) (hz₀ : z₀ ∈ basisChartTarget e a) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ m > (0 : ℝ), ∃ D > (0 : ℝ),
      Metric.closedBall z₀ (3 * r) ⊆ basisChartTarget e a ∧
      ∀ z ∈ Metric.closedBall z₀ (3 * r),
        m ≤ basisDensity g e a z ∧ basisDensity g e a z ≤ D ∧
          ∀ i : Fin n, basisCoordinateMetric g e a z i i ≤ C := by
  let T := basisChartTarget e a
  let ρ := basisDensity g e a
  let S : (Fin n → ℝ) → ℝ := fun z => ∑ i, |basisCoordinateMetric g e a z i i|
  have hT : IsOpen T := basisChartTarget_isOpen e a
  have hG (i j : Fin n) : ContinuousOn (fun z => basisCoordinateMetric g e a z i j) T :=
    (metric_entry_contDiffOn g e a i j).continuousOn
  have hS : ContinuousOn S T := continuousOn_finsetSum Finset.univ (fun i _ => (hG i i).abs)
  have hρ : ContinuousAt ρ z₀ :=
    (density_contDiffOn g e a).continuousOn.continuousAt (hT.mem_nhds hz₀)
  have hρpos : 0 < ρ z₀ :=
    metricChartDensity_pos g e a (basisInverseChart e a z₀) ((chartAt E a).map_target hz₀)
  have hSpos : 0 ≤ S z₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlow : {z | ρ z₀ / 2 < ρ z} ∈ 𝓝 z₀ :=
    hρ (Ioi_mem_nhds (by linarith : ρ z₀ / 2 < ρ z₀))
  have hhigh : {z | ρ z < ρ z₀ + 1} ∈ 𝓝 z₀ :=
    hρ (Iio_mem_nhds (by linarith : ρ z₀ < ρ z₀ + 1))
  have hsum : {z | S z < S z₀ + 1} ∈ 𝓝 z₀ :=
    (hS.continuousAt (hT.mem_nhds hz₀)) (Iio_mem_nhds (by linarith : S z₀ < S z₀ + 1))
  have hgerm : {z | z ∈ T ∧ ρ z₀ / 2 < ρ z ∧ ρ z < ρ z₀ + 1 ∧ S z < S z₀ + 1} ∈ 𝓝 z₀ :=
    Filter.inter_mem (hT.mem_nhds hz₀) (Filter.inter_mem hlow (Filter.inter_mem hhigh hsum))
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hgerm
  let r := d / 4
  have hr : 0 < r := div_pos hd (by norm_num)
  have hb : Metric.closedBall z₀ (3 * r) ⊆
      {z | z ∈ T ∧ ρ z₀ / 2 < ρ z ∧ ρ z < ρ z₀ + 1 ∧ S z < S z₀ + 1} :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hsub
  refine ⟨r, hr, S z₀ + 1, by linarith, ρ z₀ / 2, by linarith,
    ρ z₀ + 1, by linarith, fun z hz => (hb hz).1, ?_⟩
  intro z hz
  have h := hb hz
  refine ⟨h.2.1.le, h.2.2.1.le, fun i => ?_⟩
  have hi : |basisCoordinateMetric g e a z i i| ≤ S z := by
    change |basisCoordinateMetric g e a z i i| ≤ ∑ j : Fin n, |basisCoordinateMetric g e a z j j|
    exact Finset.single_le_sum (f := fun j : Fin n => |basisCoordinateMetric g e a z j j|)
      (fun j _ => abs_nonneg (basisCoordinateMetric g e a z j j)) (Finset.mem_univ i)
  exact (le_abs_self _).trans (hi.trans h.2.2.2.le)

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] in
/-- An ACTUAL bump, with genuine support inside the target and a strict
plateau around the smaller closed ball, gives a GLOBAL smooth extension and
actual ordinary derivative agreement there. The radius and chart containment
are ordinary geometric inputs, not an extension or regularity oracle. -/
theorem exists_smooth_coordinate_extension (e : Module.Basis (Fin n) ℝ E) (a : M)
    (z₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (hT : Metric.closedBall z₀ (3 * r) ⊆ basisChartTarget e a)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    ∃ F : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ F ∧
      ∀ z ∈ Metric.closedBall z₀ r,
        F z = basisCoordinateFunction e a f z ∧
        fderiv ℝ F z = fderiv ℝ (basisCoordinateFunction e a f) z := by
  let χ : ContDiffBump z₀ := {
    rIn := 2 * r
    rOut := 3 * r
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith }
  let F : (Fin n → ℝ) → ℝ := fun z => χ z * basisCoordinateFunction e a f z
  have hsupp : tsupport (χ : (Fin n → ℝ) → ℝ) ⊆ basisChartTarget e a := by
    rw [χ.tsupport_eq]
    exact hT
  have hraw := coordinate_raw_contDiffOn e a f hf
  have hlocal : ContDiffOn ℝ ∞ F (basisChartTarget e a) := χ.contDiff.contDiffOn.mul hraw
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ basisChartTarget e a
    · exact hlocal.contDiffAt ((basisChartTarget_isOpen e a).mem_nhds hz)
    · have hzero : χ =ᶠ[𝓝 z] (0 : (Fin n → ℝ) → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hsupp h))
      have hFzero : F =ᶠ[𝓝 z] (0 : (Fin n → ℝ) → ℝ) :=
        hzero.mono (fun y hy => by
          change χ y = (0 : ℝ) at hy
          change χ y * basisCoordinateFunction e a f y = 0
          rw [hy, zero_mul])
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Fin n → ℝ => (0 : ℝ)) z).congr_of_eventuallyEq hFzero
  refine ⟨F, hF, fun z hz => ?_⟩
  have hball : z ∈ Metric.ball z₀ χ.rIn :=
    (Metric.closedBall_subset_ball (by change r < 2 * r; linarith)) hz
  have hone := χ.eventuallyEq_one_of_mem_ball hball
  have heq : F =ᶠ[𝓝 z] basisCoordinateFunction e a f := hone.mono fun y hy => by
    change χ y * basisCoordinateFunction e a f y = basisCoordinateFunction e a f y
    rw [show χ y = 1 from hy, one_mul]
  exact ⟨heq.self_of_nhds, heq.fderiv_eq⟩

set_option backward.isDefEq.respectTransparency false in
private theorem energy_contDiffOn (e : Module.Basis (Fin n) ℝ E) (a : M)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (coordinateEnergy g e a f) (basisChartTarget e a) := by
  let U : NumStability.Analysis.Geometry.SmoothTangentField (𝓘(ℝ, E)) M :=
    ⟨globalGradient g f, globalGradient_contMDiff g f hf⟩
  exact coordinate_raw_contDiffOn e a (fun p => g.inner p (U p) (U p))
    (metricPairing_contMDiff g U U)

set_option backward.isDefEq.respectTransparency false in
/-- The ACTUAL supplied metric produces fixed local chart/density constants,
and the genuine bump extension closes EVERY hypothesis of the actual finite
box estimate. The radius and constants are independent of the smooth scalar
input, so the estimate can be applied to a single sequence of core approximants.
This is local chart mathematics, not an assumed global Poincare/kernel law. -/
theorem exists_chart_box_oscillation_bound (e : Module.Basis (Fin n) ℝ E) (a : M)
    (z₀ : Fin n → ℝ) (hz₀ : z₀ ∈ basisChartTarget e a) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ m > (0 : ℝ), ∃ D > (0 : ℝ),
      Metric.closedBall z₀ (3 * r) ⊆ basisChartTarget e a ∧
      (∀ z ∈ Metric.closedBall z₀ (3 * r),
        m ≤ basisDensity g e a z ∧ basisDensity g e a z ≤ D) ∧
      ∀ (f : M → ℝ) (_hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f)
        (l u : Fin n → ℝ) (_hlu : ∀ i, l i ≤ u i)
        (_hbox : coordinateBox l u ⊆ Metric.closedBall z₀ r),
      (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        (basisCoordinateFunction e a f z.2 - basisCoordinateFunction e a f z.1) ^ 2
        ∂(boxMeasure l u).prod (boxMeasure l u)) ≤
        (n : ℝ) * (boxMeasure l u).real univ *
          ∑ i, (u i - l i) ^ 2 * (C * ∫ x, coordinateEnergy g e a f x ∂boxMeasure l u) := by
  obtain ⟨r, hr, C, hC, m, hm, D, hD, hT, hb⟩ :=
    exists_local_metric_density_bounds g e a z₀ hz₀
  refine ⟨r, hr, C, hC, m, hm, D, hD, hT, fun z hz => ⟨(hb z hz).1, (hb z hz).2.1⟩, ?_⟩
  intro f hf l u hlu hbox
  obtain ⟨F, hF, hext⟩ := exists_smooth_coordinate_extension e a z₀ r hr hT f hf
  let ν := boxMeasure l u
  have hK : IsCompact (coordinateBox l u) := by
    have he : coordinateBox l u = {x | ∀ i, x i ∈ Icc (l i) (u i)} := by
      ext x
      simp only [coordinateBox, Set.mem_pi, mem_univ, forall_const, mem_ofPred_eq]
    rw [he]
    exact isCompact_pi_infinite fun _ => isCompact_Icc
  have hwide : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ (3 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hboxT : coordinateBox l u ⊆ basisChartTarget e a := hbox.trans (hwide.trans hT)
  have hiE : Integrable (coordinateEnergy g e a f) ν := by
    rw [show ν = (volume : Measure (Fin n → ℝ)).restrict (coordinateBox l u) from
      boxMeasure_eq_restrict l u]
    exact ((energy_contDiffOn g e a f hf).continuousOn.mono hboxT).integrableOn_compact hK
  have hmem : ∀ᵐ x ∂ν, x ∈ coordinateBox l u := by
    rw [show ν = (volume : Measure (Fin n → ℝ)).restrict (coordinateBox l u) from
      boxMeasure_eq_restrict l u]
    exact ae_restrict_mem hK.measurableSet
  have hpartial (i : Fin n) : (∫ x, (coordinatePartial F i x) ^ 2 ∂ν) ≤
      C * ∫ x, coordinateEnergy g e a f x ∂ν := by
    have hc : Continuous (fun x => (coordinatePartial F i x) ^ 2) :=
      ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
    have hi : Integrable (fun x => (coordinatePartial F i x) ^ 2) ν := by
      rw [show ν = (volume : Measure (Fin n → ℝ)).restrict (coordinateBox l u) from
        boxMeasure_eq_restrict l u]
      exact hc.continuousOn.integrableOn_compact hK
    have hle : ∀ᵐ x ∂ν, (coordinatePartial F i x) ^ 2 ≤ C * coordinateEnergy g e a f x :=
      hmem.mono fun x hx => by
        have hsmall := hbox hx
        have hmetric := coordinate_partial_sq_le_metric g e a f hf x (hboxT hx) i
        have hder : coordinatePartial F i x = coordinatePartial (basisCoordinateFunction e a f) i x := by
          change (fderiv ℝ F x) (Pi.single i (1 : ℝ)) =
            (fderiv ℝ (basisCoordinateFunction e a f) x) (Pi.single i (1 : ℝ))
          rw [(hext x hsmall).2]
        rw [hder]
        have hnon : 0 ≤ coordinateEnergy g e a f x :=
          metric_nonneg g (basisInverseChart e a x) (globalGradient g f (basisInverseChart e a x))
        have hdiag := (hb x (hwide hsmall)).2.2 i
        exact hmetric.trans ((mul_le_mul_of_nonneg_left hdiag hnon).trans_eq (mul_comm _ _))
    have h := integral_mono_ae hi (hiE.const_mul C) hle
    rw [integral_const_mul] at h
    exact h
  have hparent := box_double_oscillation_le l u hlu F hF
  have hpairmem : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂ν.prod ν,
      z.1 ∈ coordinateBox l u ∧ z.2 ∈ coordinateBox l u := by
    change ∀ᵐ z ∂(boxMeasure l u).prod (boxMeasure l u), _
    rw [boxMeasure_eq_restrict, Measure.prod_restrict]
    exact ae_restrict_mem (hK.prod hK).measurableSet
  have heq : (∫ z : (Fin n → ℝ) × (Fin n → ℝ), (F z.2 - F z.1) ^ 2 ∂ν.prod ν) =
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        (basisCoordinateFunction e a f z.2 - basisCoordinateFunction e a f z.1) ^ 2 ∂ν.prod ν := by
    apply integral_congr_ae
    exact hpairmem.mono fun z hz => by
      change (F z.2 - F z.1) ^ 2 =
        (basisCoordinateFunction e a f z.2 - basisCoordinateFunction e a f z.1) ^ 2
      rw [(hext z.2 (hbox hz.2)).1, (hext z.1 (hbox hz.1)).1]
  rw [heq] at hparent
  apply hparent.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpartial i) (sq_nonneg _)

end NumStability.Geometry.Manifold.RiemannianChartBoxComparison
