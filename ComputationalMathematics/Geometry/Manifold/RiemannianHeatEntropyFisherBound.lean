import ComputationalMathematics.Geometry.Manifold.RiemannianHeatFisherDerivative
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEntropyZero
import ComputationalMathematics.Analysis.Probability.EntropyDissipationComparison

/-!
# Actual positive-time entropy bound by Fisher information

On connected compact models the actual zero entropy
limit, actual heat entropy derivative, actual Fisher derivative and actual
Ricci inequality discharge EVERY premise of the existing scalar differential
comparison. No entropy/Fisher limit or differential profile is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianHeatEntropyFisherBound

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianRealHeat RiemannianHeatEntropyZero
open RiemannianHeatFisherDerivative RiemannianHeatFisherEntropy FiniteModelUnitTangentCompactness
open NumStability.Probability.Herbst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The already proved actual nonnegative-time entropy limit transports to
the SAME heat with a real time variable, without a limit hypothesis. -/
theorem realMetricHeat_entropy_tendsto_zero_real
    (u : Lp ℝ 2 (normalizedChartVolume g e)) {a b : ℝ} (ha : 0 < a)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    Tendsto (fun t : ℝ => entropy (normalizedChartVolume g e) (realMetricHeat g e t u : M → ℝ))
      atTop (𝓝 0) := by
  have h := (realMetricHeat_entropy_tendsto_zero g e ha u hu).comp tendsto_real_toNNReal_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change entropy (normalizedChartVolume g e) (realMetricHeat g e (Real.toNNReal t) u : M → ℝ) = _
  rw [Real.coe_toNNReal t ht]

/-- The existing scalar entropy-dissipation comparison, with ALL hypotheses
derived from actual heat, gives the original positive-time entropy/Fisher bound. -/
theorem heat_entropy_le_fisher_at_positive_time
    (u : Lp ℝ 2 (normalizedChartVolume g e)) (a b : ℝ) (ha : 0 < a)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b)
    (hc : 0 < completedRicciLowerConstant g) (s : ℝ) (hs : 0 < s) :
    entropy (normalizedChartVolume g e) (realMetricHeat g e s u : M → ℝ) ≤
      heatFisherLogCurve g e u s / (2 * completedRicciLowerConstant g) := by
  let c := completedRicciLowerConstant g
  let F := heatFisherLogCurve g e u
  let E := fun t : ℝ => entropy (normalizedChartVolume g e) (realMetricHeat g e (s+t) u : M → ℝ)
  let I := fun t : ℝ => F (s+t)
  let J := fun t : ℝ => deriv F (s+t)
  have hE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (-I t) t := by
    have htime : 0 < s+t := by linarith
    have hd := realMetricHeat_entropy_fisher_hasDerivAt g e u a b ha hu (s+t) htime
    rw [← heatFisherLogCurve_eq_heatFisherInformation g e u a b ha hu (s+t) htime] at hd
    simpa only [mul_one] using! hd.comp t ((hasDerivAt_id t).const_add s)
  have hI (t : ℝ) (ht : 0 ≤ t) : HasDerivAt I (J t) t := by
    have htime : 0 < s+t := by linarith
    have hd : HasDerivAt F (deriv F (s+t)) (s+t) :=
      (heatFisherLogCurve_hasDerivAt g e u ha htime hu).differentiableAt.hasDerivAt
    simpa only [mul_one] using! hd.comp t ((hasDerivAt_id t).const_add s)
  have hJ (t : ℝ) (ht : 0 ≤ t) : J t ≤ -(2*c)*I t := by
    have htime : 0 < s+t := by linarith
    simpa only [neg_mul] using heatFisherLogCurve_derivative_le g e u ha htime hu
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ I t :=
    heatFisherLogCurve_nonneg g e u a b ha hu (s+t) (by linarith)
  have hlimit : Tendsto E atTop (𝓝 0) :=
    (realMetricHeat_entropy_tendsto_zero_real g e u ha hu).comp
      (tendsto_atTop_add_const_left atTop s tendsto_id)
  have h := NumStability.Probability.EntropyDissipationComparison.entropy_le_fisher_div E I J (2*c)
    (by dsimp [c]; positivity) hE hI hJ hnonneg hlimit
  simpa only [E, I, add_zero] using h

end NumStability.Geometry.Manifold.RiemannianHeatEntropyFisherBound
