import ComputationalMathematics.Geometry.Manifold.RiemannianInverseChartLipschitz
import ComputationalMathematics.Analysis.Geometry.MatrixQuadraticSeminorm

/-!
# Genuine local chart increments with a universal frozen-metric factor

The actual supplied metric produces an actual open chart
ball on which its canonical distance is bounded by 9/2 times the literal frozen
quadratic seminorm. Thus every original intrinsic Lipschitz function has a
uniform-factor coordinate increment bound. The radius depends on the metric;
the factor 9/2 is universal. No coordinate norm or topology is replaced.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff NNReal ENNReal Matrix
namespace NumStability.Geometry.Manifold.RiemannianFrozenChartLipschitzControl

open FrozenMetricGramComparison BasisChartCoordinates BasisChartDifferentialTransport
open ChartDistancePathControl CanonicalRiemannianDistance
open NumStability.Analysis.Geometry.MatrixQuadraticSeminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  {ι : Type*} [Fintype ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p))

/-- Actual smooth positive metric data produce a chart ball and a fixed
universal factor in the actual canonical-distance/frozen-quadratic bound. -/
theorem exists_frozenChart_distance_bound (e : Module.Basis ι ℝ E) (a : M)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ r > (0 : ℝ), Metric.ball x r ⊆ basisChartTarget e a ∧
      ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
        dist (basisInverseChart e a y) (basisInverseChart e a z) ≤
          (9/2 : ℝ)*quadraticSeminorm (basisCoordinateMetric g e a x)
            ((basisCoordinateMetric_posDef g e a x hx).posSemidef) (z-y) := by
  let : MetricSpace M := canonicalMetricSpace g
  obtain ⟨U, hU, hxU, hUS, hcomp⟩ :=
    exists_basisMetric_open_comparison g e a x hx (1/2) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let G := basisCoordinateMetric g e a
  have hcmp (z : ι → ℝ) (hz : z ∈ Metric.ball x r) (v : ι → ℝ) :
      (1/2 : ℝ)*gramNorm G x v ≤ gramNorm G z v ∧
        gramNorm G z v ≤ (3/2 : ℝ)*gramNorm G x v := by
    have h := hcomp z (hball hz) v
    norm_num at h
    exact h
  refine ⟨r, hr, hball.trans hUS, ?_⟩
  intro y hy z hz
  have hrelative (w : ι → ℝ) (hw : w ∈ Metric.ball x r) (v : ι → ℝ) :
      gramNorm G w v ≤ (3 : ℝ)*gramNorm G y v := by
    have hu := (hcmp w hw v).2
    have hl := (hcmp y hy v).1
    linarith
  have he := canonicalEDist_chartLine_le g e a (Metric.ball x r) (convex_ball x r)
    (hball.trans hUS) y z hy hz 3 hrelative
  have hsize : (3 : ℝ)*gramNorm G y (z-y) ≤ (9/2 : ℝ)*gramNorm G x (z-y) := by
    have h := (hcmp y hy (z-y)).2
    linarith
  change dist (basisInverseChart e a y) (basisInverseChart e a z) ≤
    (9/2 : ℝ)*gramNorm G x (z-y)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [← edist_dist, canonicalMetricSpace_edist]
  exact he.trans (ENNReal.ofReal_le_ofReal hsize)

/-- Original intrinsic K-Lipschitz control yields a coordinate increment
bound in the actual frozen positive quadratic seminorm, with a universal factor. -/
theorem exists_intrinsic_frozenChart_lipschitz (e : Module.Basis ι ℝ E) (a : M)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a)
    (f : M → ℝ) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K f) :
    ∃ r > (0 : ℝ), Metric.ball x r ⊆ basisChartTarget e a ∧
      ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
        |f (basisInverseChart e a y)-f (basisInverseChart e a z)| ≤
          ((9/2 : ℝ)*(K : ℝ))*quadraticSeminorm (basisCoordinateMetric g e a x)
            ((basisCoordinateMetric_posDef g e a x hx).posSemidef) (z-y) := by
  let : MetricSpace M := canonicalMetricSpace g
  obtain ⟨r, hr, hT, hdist⟩ := exists_frozenChart_distance_bound g e a x hx
  refine ⟨r, hr, hT, ?_⟩
  intro y hy z hz
  have hf := hLip.dist_le_mul (basisInverseChart e a y) (basisInverseChart e a z)
  change |f (basisInverseChart e a y)-f (basisInverseChart e a z)| ≤
    (K : ℝ)*dist (basisInverseChart e a y) (basisInverseChart e a z) at hf
  exact hf.trans ((mul_le_mul_of_nonneg_left (hdist y hy z hz) K.coe_nonneg).trans_eq (by ring))

end NumStability.Geometry.Manifold.RiemannianFrozenChartLipschitzControl
