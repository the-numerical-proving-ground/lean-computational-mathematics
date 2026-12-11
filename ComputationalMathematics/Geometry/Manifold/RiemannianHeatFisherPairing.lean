import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphFisherCurvature
import ComputationalMathematics.Geometry.Manifold.RiemannianPositiveGraphComposition
import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphPairing
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatLaplacianDerivative
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatFisherEntropy

/-!
# Actual heat Laplacian time derivative paired with the actual logarithm

Both actual closed-graph pairs, the actual logarithm
Laplacian and original-L2 symmetry give the precise integrated pairing needed
for Fisher time differentiation. Literal product integrability is proved.
No spatial smoothness or Fisher evolution identity is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianHeatFisherPairing

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianRealHeat
open RiemannianHeatEnergyRange RiemannianHeatEntropyEvolution RiemannianHeatGraphEnergyApproximation
open RiemannianHeatLaplacianDerivative RiemannianClosedGraphGamma
open RiemannianClosedGraphFisherCurvature RiemannianPositiveGraphComposition RiemannianClosedGraphPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- Actual closed-graph symmetry and the actual closed-domain logarithm
identify the heat-Laplacian time derivative pairing and derive integrability. -/
theorem actual_heat_laplacian_logarithm_pairing
    (u : Lp ℝ 2 (normalizedChartVolume g e)) {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    let h := realMetricHeat g e t u
    let z := metricHeatWeakLaplacian g e t u
    let w := metricHeatWeakLaplacian g e (t/2) (metricHeatWeakLaplacian g e (t/2) u)
    let hg := heat_pair_mem_closedGraph g e u ht
    let hb := realMetricHeat_ae_interval g e ht.le u hu
    Integrable (fun p => w p * Real.log (h p)) (normalizedChartVolume g e) ∧
    (∫ p, w p * Real.log (h p) ∂normalizedChartVolume g e) =
      (∫ p, (z p)^2 / h p ∂normalizedChartVolume g e) -
        (∫ p, z p * closedGraphGamma g e h z hg a b hb p / (h p)^2
          ∂normalizedChartVolume g e) := by
  dsimp only
  let μ := normalizedChartVolume g e
  let h := realMetricHeat g e t u
  let z := metricHeatWeakLaplacian g e t u
  let w := metricHeatWeakLaplacian g e (t/2) (metricHeatWeakLaplacian g e (t/2) u)
  have hg := heat_pair_mem_closedGraph g e u ht
  have hb := realMetricHeat_ae_interval g e ht.le u hu
  let G := closedGraphGamma g e h z hg a b hb
  obtain ⟨v, q, hvq, hv, hvbound, hq⟩ := exists_logarithm_closed_graph g e h z hg a b ha hb
  have hp := closedGraph_pairing_closed g e z w v q
    (actual_heat_laplacian_derivative_pair_mem_closedGraph g e u ht) hvq
  have hl : (fun p => inner ℝ (w p) (v p)) =ᵐ[μ]
      (fun p => w p * Real.log (h p)) := by
    filter_upwards [hv] with p hval
    simp only [RCLike.inner_apply, conj_trivial]
    change v p * w p = _
    rw [hval, mul_comm]
  have hleft : inner ℝ w v = ∫ p, w p * Real.log (h p) ∂μ :=
    (L2.inner_def w v).trans (integral_congr_ae hl)
  have hcurv := closedGraph_fisher_curvature g e h z hg a b ha hb
  have hright : inner ℝ z q = (∫ p, (z p)^2 / h p ∂μ) -
      (∫ p, z p * G p / (h p)^2 ∂μ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ p, (z p)^2 / h p - z p * G p / (h p)^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hq] with p hval
        simp only [RCLike.inner_apply, conj_trivial]
        change q p * z p = _
        rw [hval]
        simp only [div_eq_mul_inv]
        ring
      _ = _ := integral_sub hcurv.1 hcurv.2.1
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) w v).congr hl, ?_⟩
  rw [← hleft, ← hright]
  exact hp

end NumStability.Geometry.Manifold.RiemannianHeatFisherPairing
