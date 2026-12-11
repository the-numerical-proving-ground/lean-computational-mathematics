import ComputationalMathematics.Geometry.Manifold.RiemannianL2WeakHeatEquation
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatGraphEnergyApproximation

/-!
# Actual positive-time derivative of the heat weak Laplacian

The genuine CFC preimage semigroup law descends to the
real heat. Splitting at half time differentiates the actual weak Laplacian
along an actual fixed-input heat orbit, whose pair belongs to the same closed
smooth graph. No time-regularity or generator-domain profile is supplied.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianHeatLaplacianDerivative

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianHeatEnergyRange
open RiemannianComplexResolvent RiemannianL2Heat RiemannianRealHeat
open RiemannianL2WeakHeatEquation RiemannianHeatGraphEnergyApproximation
open RiemannianSmoothL2Core RiemannianLaplacianL2
open NumStability.MeasureTheory.Function
open NumStability.Analysis.InnerProductSpace
open DenseSymmetricGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual CFC preimage addition law transports through the original real inclusion. -/
theorem metricHeatPreimage_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    metricHeatPreimage g e (s+t) = realMetricHeat g e s * metricHeatPreimage g e t := by
  ext1 u
  have he : L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (metricHeatPreimage g e (s+t) u) =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (realMetricHeat g e s (metricHeatPreimage g e t u)) := by
    rw [ofReal_metricHeatPreimage, ofReal_realMetricHeat, ofReal_metricHeatPreimage]
    rw [DirichletCFCHeatRegularization.preimageOperator_add (complexMetricResolvent g e) hs ht]
    rfl
  have hr := congrArg (L2ComplexCoordinates.realPart (normalizedChartVolume g e)) he
  simpa only [L2ComplexCoordinates.realPart_ofReal, mul_apply_eq_comp] using hr

/-- The actual weak Laplacian at s+t is heat(s) applied to its actual t snapshot. -/
theorem metricHeatWeakLaplacian_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    metricHeatWeakLaplacian g e (s+t) = realMetricHeat g e s * metricHeatWeakLaplacian g e t := by
  unfold metricHeatWeakLaplacian
  rw [realMetricHeat_add g e hs ht.le, metricHeatPreimage_add g e hs ht, mul_sub]

/-- Actual half-time heat factorization supplies the genuine Lp2 derivative
of the SAME weak Laplacian, at every positive time and every original input. -/
theorem metricHeatWeakLaplacian_hasDerivAt (u : Lp ℝ 2 (normalizedChartVolume g e))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => metricHeatWeakLaplacian g e s u)
      (metricHeatWeakLaplacian g e (t/2) (metricHeatWeakLaplacian g e (t/2) u)) t := by
  let a := t/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hat : a < t := by dsimp [a]; linarith
  have hmid : t-a = a := by dsimp [a]; ring
  have hd := (realMetricHeat_hasDerivAt g e (metricHeatWeakLaplacian g e a u)
    (show 0 < t-a by linarith)).scomp t ((hasDerivAt_id t).sub_const a)
  simp only [one_smul, hmid] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hat] with s hs
  have he := congrArg (fun A : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
      Lp ℝ 2 (normalizedChartVolume g e) => A u)
    (metricHeatWeakLaplacian_add g e (show 0 ≤ s-a by linarith) ha)
  simpa only [sub_add_cancel, mul_apply_eq_comp, Function.comp_apply, id_eq] using he

/-- The actual weak Laplacian and its actual time derivative form a pair in
the SAME closed smooth metric-Laplacian graph, without a domain assumption. -/
theorem actual_heat_laplacian_derivative_pair_mem_closedGraph
    (u : Lp ℝ 2 (normalizedChartVolume g e)) {t : ℝ} (ht : 0 < t) :
    (metricHeatWeakLaplacian g e t u,
      metricHeatWeakLaplacian g e (t/2) (metricHeatWeakLaplacian g e (t/2) u)) ∈
      closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) := by
  have ha : 0 < t/2 := by positivity
  have haa : t/2+t/2 = t := by ring
  have h := heat_pair_mem_closedGraph g e (metricHeatWeakLaplacian g e (t/2) u) ha
  have he := congrArg (fun A : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
      Lp ℝ 2 (normalizedChartVolume g e) => A u)
    (metricHeatWeakLaplacian_add g e ha.le ha)
  rw [haa] at he
  change metricHeatWeakLaplacian g e t u =
    realMetricHeat g e (t/2) (metricHeatWeakLaplacian g e (t/2) u) at he
  rwa [← he] at h

end NumStability.Geometry.Manifold.RiemannianHeatLaplacianDerivative
