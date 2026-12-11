import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradientConstants
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEntropyLimit

/-!
# Heat entropy tends to zero on connected compact metric manifolds

The actual completed-gradient kernel identifies the actual stationary projection
with the literal global mean. Probability volume makes the entropy of that
constant zero. The existing strong-L2 entropy limit consequently tends to zero
for every input with a positive lower bound and a finite upper bound AE.

The mean-projection entropy identity itself requires no preconnectedness.
The heat limit uses explicit preconnectedness and the already derived global
kernel identity. Original model, tangent, Lp and energy norms, nonorientable
models and all finite dimensions including zero are retained. No ergodicity,
entropy-limit or approximation profile is assumed. Quantitative entropy decay,
Fisher identification, logarithmic Sobolev and concentration remain separate.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianHeatEntropyZero

open RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianRealHeat RiemannianHeatMean RiemannianHeatStationaryProjection
open RiemannianCompletedGradientConstants RiemannianHeatEntropyLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [PreconnectedSpace M] {n : ℕ}
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

omit [T2Space M] [PreconnectedSpace M] in
/-- The literal entropy of the actual L2 mean projection is zero. -/
theorem entropy_meanProjection (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    NumStability.Probability.Herbst.entropy (normalizedChartVolume g e)
      (meanProjection g e u : M → ℝ) = 0 := by
  let c : ℝ := ∫ p, u p ∂normalizedChartVolume g e
  have hm : (meanProjection g e u : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun _ => c := by
    rw [meanProjection_apply]
    filter_upwards [Lp.coeFn_smul c (realUnit g e),
      Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))]
      with p hs h1
    have hunit : realUnit g e p = 1 := by
      simpa only [RiemannianHeatMean.realUnit, Function.const_apply] using h1
    change (c • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) p = c
    rw [hs]
    change c * realUnit g e p = c
    rw [hunit, mul_one]
  have hi := integral_congr_ae hm
  have hl := integral_congr_ae (hm.fun_comp (fun x : ℝ => x * Real.log x))
  simp only [Function.comp_apply] at hl
  unfold NumStability.Probability.Herbst.entropy
  rw [hl, hi]
  simp

/-- Actual positive bounded heat entropy tends to zero on every connected model. -/
theorem realMetricHeat_entropy_tendsto_zero {a b : ℝ} (ha : 0 < a)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, a ≤ u p ∧ u p ≤ b) :
    Tendsto (fun t : ℝ≥0 => NumStability.Probability.Herbst.entropy
      (normalizedChartVolume g e) (realMetricHeat g e t u : M → ℝ)) atTop (𝓝 0) := by
  have h := realMetricHeat_entropy_tendsto_stationaryProjection g e ha u hu
  rw [stationaryProjection_eq_meanProjection g e u, entropy_meanProjection g e u] at h
  exact h

end NumStability.Geometry.Manifold.RiemannianHeatEntropyZero
