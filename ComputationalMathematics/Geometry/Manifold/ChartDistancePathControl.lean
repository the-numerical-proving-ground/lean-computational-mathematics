import ComputationalMathematics.Geometry.Manifold.FrozenMetricGramComparison
import ComputationalMathematics.Geometry.Manifold.RiemannianGeodesicVelocity
import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianDistance
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Actual straight-chart distance upper control and short-path localization

A genuine coordinate affine line is lifted through the EXISTING chart. Its
actual manifold derivative and actual metric pairing give its actual speed;
the proved frozen-Gram estimate bounds its literal path lintegral. The actual
canonical distance is therefore bounded ABOVE by the corresponding frozen
Gram chord, on a true coordinate ball produced from actual metric data.

For the LOWER-bound route, actual distance <= initial-subpath length implies
that every sufficiently short genuine C1 path stays in a chosen actual metric
ball. The pinned near-minimizer producer therefore gives actual near-minimizers
confined in any prescribed neighborhood. No path-confinement or geodesic oracle
is assumed. Original model norms/atlas unchanged; the g-fiber structure is
scoped ONLY to actual path norm/length data as CanonicalRiemannianDistance.
All finite bases including empty bases and constant paths are allowed.

The frozen-chord lower integral inequality and the sharp distance asymptotic
are subsequent obligations, not conclusions asserted by these path controls.
Smooth minimizing-geodesic regularity remains open.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.ChartDistancePathControl

open NumStability.Analysis.Geometry.CompactMetricEllipsoids
open NumStability.Analysis.Geometry.CoordinateKoszul
open FrozenMetricGramComparison BasisChartCoordinates
open RiemannianGeodesicSmoothCurve RiemannianGeodesicEnergy RiemannianGeodesicVelocity
open CanonicalRiemannianDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The actual coordinate straight line, lifted through the actual chart. -/
def chartLine (e : Module.Basis ι ℝ E) (a : M) (x y : ι → ℝ) (t : ℝ) : M :=
  (chartAt E a).symm (e.equivFunL.symm (AffineMap.lineMap x y t))

set_option backward.isDefEq.respectTransparency false in
/-- Genuine chart chain rule gives the actual supplied-metric speed of the
actual lifted straight line; no geodesic or velocity profile is assumed. -/
theorem chartLine_pathNorm (e : Module.Basis ι ℝ E) (a : M) (x y : ι → ℝ) (t : ℝ)
    (ht : AffineMap.lineMap x y t ∈ basisChartTarget e a) :
    letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
      ⟨g.toRiemannianMetric⟩
    ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (chartLine e a x y) t (1 : ℝ)‖ =
      gramNorm (basisCoordinateMetric g e a) (AffineMap.lineMap x y t) (y - x) := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  let α : ℝ → CoordinateVector ι × CoordinateVector ι :=
    fun s => (AffineMap.lineMap x y s, y - x)
  have hposition : HasDerivAt (fun s => (α s).1) (α t).2 t := AffineMap.hasDerivAt_lineMap
  have hv := mfderiv_liftedCurve_of_position_hasDerivAt e a α t ht hposition
  have he := metricEnergy_eq_actualMetric g e a α t ht
  change ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ)‖ = _
  calc
    _ = Real.sqrt (metricEnergy (basisCoordinateMetric g e a) α t) := by
      rw [norm_eq_sqrt_real_inner]
      apply congrArg Real.sqrt
      change g.inner (liftedCurve e a α t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (liftedCurve e a α) t (1 : ℝ)) = _
      rw [hv]
      exact he.symm
    _ = _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a genuine convex coordinate domain, an actual frozen-Gram upper
estimate gives the actual canonical distance upper bound by a straight path.
The final neighborhood theorem below derives this comparison from actual g. -/
theorem canonicalEDist_chartLine_le (e : Module.Basis ι ℝ E) (a : M)
    (U : Set (ι → ℝ)) (hU : Convex ℝ U) (hUS : U ⊆ basisChartTarget e a)
    (x y : ι → ℝ) (hx : x ∈ U) (hy : y ∈ U) (C : ℝ)
    (hcomp : ∀ z ∈ U, ∀ v : ι → ℝ,
      gramNorm (basisCoordinateMetric g e a) z v ≤
        C * gramNorm (basisCoordinateMetric g e a) x v) :
    canonicalEDist g ((chartAt E a).symm (e.equivFunL.symm x))
      ((chartAt E a).symm (e.equivFunL.symm y)) ≤
      ENNReal.ofReal (C * gramNorm (basisCoordinateMetric g e a) x (y - x)) := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  let α : ℝ → CoordinateVector ι × CoordinateVector ι :=
    fun t => (AffineMap.lineMap x y t, y - x)
  have hline : ContDiff ℝ ∞ (fun t : ℝ => AffineMap.lineMap x y t) := by
    simpa only [AffineMap.lineMap_apply_module'] using!
      ((contDiff_id.smul (contDiff_const (c := y - x))).add (contDiff_const (c := x)) :
        ContDiff ℝ ∞ (fun t : ℝ => t • (y - x) + x))
  have hα : ContDiff ℝ ∞ α := hline.prodMk contDiff_const
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap x y t ∈ U :=
    hU.lineMap_mem hx hy ht
  have hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (chartLine e a x y) (Icc (0 : ℝ) 1) := by
    exact liftedCurve_contMDiffOn e a α _ hα.contDiffOn (fun t ht => hUS (hmem t ht))
  have hlen : canonicalPathELength g (chartLine e a x y) 0 1 ≤
      ENNReal.ofReal (C * gramNorm (basisCoordinateMetric g e a) x (y - x)) := by
    change Manifold.pathELength (𝓘(ℝ, E)) (chartLine e a x y) 0 1 ≤ _
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    calc
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1,
          ENNReal.ofReal (C * gramNorm (basisCoordinateMetric g e a) x (y - x)) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        rw [← ofReal_norm, chartLine_pathNorm g e a x y t (hUS (hmem t ht))]
        exact ENNReal.ofReal_le_ofReal (hcomp _ (hmem t ht) (y - x))
      _ = _ := by simp only [setLIntegral_const, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one]
  have hd := (canonicalEDist_le_length g (hγ.of_le (by simp)) zero_le_one).trans hlen
  simpa only [chartLine, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hd

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth positive g produces a TRUE coordinate ball on which the
straight-path distance upper estimate is within 1+epsilon of the actual frozen
Gram chord. No frozen comparison or normal-coordinate premise is supplied. -/
theorem exists_chart_distance_upper (e : Module.Basis ι ℝ E) (a : M)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), Metric.ball x r ⊆ basisChartTarget e a ∧
      ∀ y ∈ Metric.ball x r,
        canonicalEDist g ((chartAt E a).symm (e.equivFunL.symm x))
          ((chartAt E a).symm (e.equivFunL.symm y)) ≤
          ENNReal.ofReal ((1 + ε) * gramNorm (basisCoordinateMetric g e a) x (y - x)) := by
  obtain ⟨U, hU, hxU, hUS, hcomp⟩ := exists_basisMetric_open_comparison g e a x hx ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  refine ⟨r, hr, hball.trans hUS, fun y hy => ?_⟩
  apply canonicalEDist_chartLine_le g e a (Metric.ball x r) (convex_ball x r)
    (hball.trans hUS) x y (Metric.mem_ball_self hr) hy (1 + ε)
  intro z hz v
  simpa only [gramNorm, quadratic] using (hcomp z (hball hz) v).2

section ActualMetricBalls
variable [T3Space M] [PreconnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual sufficiently short C1 path stays in the actual canonical
metric ball, since distance is bounded by each genuine initial subpath length.
This supplies the no-escape step for the sharp LOWER-distance argument. -/
theorem short_path_stays_metricBall (γ : ℝ → M)
    (hγ : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ)
    (x : M) (h₀ : γ 0 = x) (r : ℝ)
    (hlen : canonicalPathELength g γ 0 1 < ENNReal.ofReal r) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x r := by
  let : MetricSpace M := canonicalMetricSpace g
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  intro t ht
  have hd := canonicalEDist_le_length g hγ.contMDiffOn ht.1
  rw [h₀] at hd
  have hm : canonicalPathELength g γ 0 t ≤ canonicalPathELength g γ 0 1 := by
    change Manifold.pathELength (𝓘(ℝ, E)) γ 0 t ≤ Manifold.pathELength (𝓘(ℝ, E)) γ 0 1
    exact Manifold.pathELength_mono (I := 𝓘(ℝ, E)) (γ := γ) le_rfl ht.2
  have he : edist x (γ t) < ENNReal.ofReal r := by
    rw [canonicalMetricSpace_edist]
    exact (hd.trans hm).trans_lt hlen
  simpa only [Metric.mem_ball, dist_comm] using (edist_lt_ofReal.mp he)

set_option backward.isDefEq.respectTransparency false in
/-- A genuine neighborhood and the proved no-escape lemma force actual
near-minimizers from the pinned path producer to stay in that neighborhood.
No confinement/path/geodesic oracle is an input. -/
theorem exists_near_minimizers_in_neighborhood (x : M) (S : Set M) (hS : S ∈ 𝓝 x) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ r > (0 : ℝ), ∀ (y : M) (ρ : ℝ≥0∞),
      canonicalEDist g x y < ρ → ρ ≤ ENNReal.ofReal r →
      ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
        ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ ∧
        canonicalPathELength g γ 0 1 < ρ ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
  let : MetricSpace M := canonicalMetricSpace g
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r, hr, fun y ρ hρ hρr => ?_⟩
  obtain ⟨γ, h₀, h₁, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓘(ℝ, E)) hρ zero_lt_one
  refine ⟨γ, h₀, h₁, hγ, hlen, ?_⟩
  intro t ht
  exact hball (short_path_stays_metricBall g γ hγ x h₀ r (hlen.trans_le hρr) t ht)

end ActualMetricBalls
end NumStability.Geometry.Manifold.ChartDistancePathControl
