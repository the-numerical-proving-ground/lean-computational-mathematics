import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphPositiveTests
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEntropyEvolution
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatGraphEnergyApproximation

/-!
# Actual entropy dissipation identified with actual heat Fisher information

The actual positive-time heat graph membership and
actual Markov interval preservation supply the constructed Fisher state. The
already proved honest entropy derivative is identified with minus that ACTUAL
Fisher integral through the proved logarithm test. No entropy-flow, Fisher,
spatial-smoothing or graph profile is supplied. All original norms and finite
dimensions including zero remain; Fisher decay and LSI remain later.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianHeatFisherEntropy

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianRealHeat RiemannianHeatEnergyRange
open RiemannianHeatGraphEnergyApproximation RiemannianHeatEntropyEvolution
open RiemannianClosedGraphPositiveTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- The ACTUAL Fisher integral for the ACTUAL positive-time heat state.
Graph membership and the original interval law are derived, not assumed. -/
def heatFisherInformation
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (a b : ℝ)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) (t : ℝ) (ht : 0 < t) : ℝ :=
  fisherInformation g e (realMetricHeat g e t u) (metricHeatWeakLaplacian g e t u)
    (heat_pair_mem_closedGraph g e u ht) a b (realMetricHeat_ae_interval g e ht.le u hu)

/-- The actual preserved positive lower bound makes actual heat Fisher
nonnegative, including constant states and zero-dimensional models. -/
theorem heatFisherInformation_nonneg
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (a b : ℝ) (ha : 0 < a)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) (t : ℝ) (ht : 0 < t) :
    0 ≤ heatFisherInformation g e u a b hu t ht :=
  fisherInformation_nonneg g e (realMetricHeat g e t u) (metricHeatWeakLaplacian g e t u)
    (heat_pair_mem_closedGraph g e u ht) a b ha (realMetricHeat_ae_interval g e ht.le u hu)

/-- Honest actual entropy differentiation is minus the CONSTRUCTED actual
Fisher information. Every heat graph and logarithm-test premise is proved
from the actual operators and original initial bounds. -/
theorem realMetricHeat_entropy_fisher_hasDerivAt
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (a b : ℝ) (ha : 0 < a)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
      (realMetricHeat g e s u : M → ℝ)) (-heatFisherInformation g e u a b hu t ht) t := by
  have hd := realMetricHeat_entropy_hasDerivAt g e (a := a) (b := b) ha ht u hu
  apply hd.congr_deriv
  have hf := fisherInformation_eq_logarithm_pairing g e (realMetricHeat g e t u)
    (metricHeatWeakLaplacian g e t u) (heat_pair_mem_closedGraph g e u ht)
    a b ha (realMetricHeat_ae_interval g e ht.le u hu)
  change (∫ p, Real.log (realMetricHeat g e t u p) * metricHeatWeakLaplacian g e t u p
    ∂normalizedChartVolume g e) = -fisherInformation g e (realMetricHeat g e t u)
      (metricHeatWeakLaplacian g e t u) (heat_pair_mem_closedGraph g e u ht)
      a b (realMetricHeat_ae_interval g e ht.le u hu)
  rw [hf, neg_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => mul_comm _ _)

end NumStability.Geometry.Manifold.RiemannianHeatFisherEntropy
