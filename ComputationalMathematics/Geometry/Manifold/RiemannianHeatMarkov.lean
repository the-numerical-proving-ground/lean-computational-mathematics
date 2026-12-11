import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCEulerConvergence
import ComputationalMathematics.Geometry.Manifold.RiemannianCFCResolvent
import ComputationalMathematics.Geometry.Manifold.RiemannianRealHeat
import ComputationalMathematics.MeasureTheory.Function.LpOrderIntervalClosed

/-!
# Genuine order preservation of the actual Riemannian heat operator

Actual positive variational resolvents equal the actual rational CFC values.
Their powers preserve the actual AE positive cone and unit interval. The genuine
operator-norm Euler limit and actual norm-closed AE sets transfer these properties
to the SAME constructed real heat on the SAME normalized metric volume. Time zero
uses its actual identity. No positivity, Markov, approximation or limit profile
is supplied as a premise. All finite models including zero are retained.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianHeatMarkov

open RiemannianVolumeGluing RiemannianVolumeMass RiemannianHeatMean
open RiemannianMarkovResolvent RiemannianComplexResolvent RiemannianCFCResolvent
open RiemannianRealHeat
open NumStability.Analysis.InnerProductSpace
open NumStability.MeasureTheory.Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
local instance : Nontrivial (Lp ℂ 2 (normalizedChartVolume g e)) := complexL2_nontrivial g e

private theorem step_power_nonneg (h : ℝ) (hh : 0 < h) (k : ℕ)
    (f : Lp ℝ 2 (normalizedChartVolume g e))
    (hf : ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ f x) :
    ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ ((metricStepResolvent g e h hh) ^ k) f x := by
  induction k with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hf
  | succ k ih =>
    rw [pow_succ']
    exact metricStepResolvent_nonneg g e h hh _ ih

private theorem step_power_unitInterval (h : ℝ) (hh : 0 < h) (k : ℕ)
    (f : Lp ℝ 2 (normalizedChartVolume g e))
    (hf : ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ᵐ x ∂normalizedChartVolume g e,
      0 ≤ ((metricStepResolvent g e h hh) ^ k) f x ∧
        ((metricStepResolvent g e h hh) ^ k) f x ≤ 1 := by
  induction k with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hf
  | succ k ih =>
    rw [pow_succ']
    exact metricStepResolvent_unitInterval g e h hh _ ih

private theorem complex_step_ofReal (h : ℝ) (hh : 0 < h)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    DirichletCFCResolvent.step (complexMetricResolvent g e) h
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f) =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (metricStepResolvent g e h hh f) := by
  rw [← ofReal_metricCFCStep g e h f, metricCFCStep_eq_metricStepResolvent g e h hh f]

private theorem complex_step_power_ofReal (h : ℝ) (hh : 0 < h) (k : ℕ)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    ((DirichletCFCResolvent.step (complexMetricResolvent g e) h) ^ k)
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f) =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (((metricStepResolvent g e h hh) ^ k) f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change DirichletCFCResolvent.step (complexMetricResolvent g e) h
        (((DirichletCFCResolvent.step (complexMetricResolvent g e) h) ^ k)
          (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f)) = _
    rw [ih, complex_step_ofReal g e h hh]
    rfl

private def realEuler (t : ℝ) (n : ℕ) (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    Lp ℝ 2 (normalizedChartVolume g e) :=
  L2ComplexCoordinates.realPart (normalizedChartVolume g e)
    (DirichletCFCEulerConvergence.eulerOperator (complexMetricResolvent g e) t n
      (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f))

private theorem realEuler_eq_step_power {t : ℝ} (ht : 0 < t) (n : ℕ)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    realEuler g e t n f =
      ((metricStepResolvent g e (t / ((n + 1 : ℕ) : ℝ)) (div_pos ht (by positivity))) ^
        (n + 1)) f := by
  unfold realEuler
  rw [DirichletCFCEulerConvergence.eulerOperator_eq_step_power (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e) ht n]
  change L2ComplexCoordinates.realPart (normalizedChartVolume g e)
      (((DirichletCFCResolvent.step (complexMetricResolvent g e)
        (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))
          (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f)) = _
  rw [complex_step_power_ofReal g e _ (div_pos ht (by positivity)),
    L2ComplexCoordinates.realPart_ofReal]

private theorem tendsto_realEuler {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 (normalizedChartVolume g e)) :
    Tendsto (fun n => realEuler g e t n f) atTop (nhds (realMetricHeat g e t f)) := by
  have hc : Continuous (fun T : Lp ℂ 2 (normalizedChartVolume g e) →L[ℂ]
      Lp ℂ 2 (normalizedChartVolume g e) => L2ComplexCoordinates.realPart
      (normalizedChartVolume g e) (T (L2ComplexCoordinates.ofReal
        (normalizedChartVolume g e) f))) :=
    (L2ComplexCoordinates.realPart (normalizedChartVolume g e)).continuous.comp
      (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (normalizedChartVolume g e))
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) f)).continuous
  exact (hc.tendsto (DirichletCFCHeat.heat (complexMetricResolvent g e) t)).comp
    (DirichletCFCEulerConvergence.tendsto_eulerOperator (complexMetricResolvent g e)
      (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e) ht)

/-- The SAME actual real heat preserves AE positivity for EVERY real L2 input. -/
theorem realMetricHeat_nonneg {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 (normalizedChartVolume g e))
    (hf : ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ f x) :
    ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ realMetricHeat g e t f x := by
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    simpa only [realMetricHeat_zero, one_apply_eq_self] using hf
  · apply LpOrderIntervalClosed.isClosed_aeNonneg.mem_of_tendsto (tendsto_realEuler g e ht f)
    apply Filter.Eventually.of_forall
    intro n
    rw [realEuler_eq_step_power g e hpos n f]
    exact step_power_nonneg g e _ _ _ f hf

/-- Genuine variational approximation and norm-closed AE intervals prove the actual Markov bound. -/
theorem realMetricHeat_unitInterval {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 (normalizedChartVolume g e))
    (hf : ∀ᵐ x ∂normalizedChartVolume g e, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ᵐ x ∂normalizedChartVolume g e,
      0 ≤ realMetricHeat g e t f x ∧ realMetricHeat g e t f x ≤ 1 := by
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    simpa only [realMetricHeat_zero, one_apply_eq_self] using hf
  · have hone : (realUnit g e : M → ℝ) =ᵐ[normalizedChartVolume g e] fun _ => 1 :=
      Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))
    have hF : ∀ᶠ n in atTop, ∀ᵐ x ∂normalizedChartVolume g e,
        0 ≤ realEuler g e t n f x ∧ realEuler g e t n f x ≤ realUnit g e x := by
      apply Filter.Eventually.of_forall
      intro n
      rw [realEuler_eq_step_power g e hpos n f]
      have hn := step_power_unitInterval g e (t / ((n + 1 : ℕ) : ℝ))
        (div_pos hpos (by positivity)) (n + 1) f hf
      filter_upwards [hn, hone] with x hx hu
      exact ⟨hx.1, hx.2.trans_eq hu.symm⟩
    have hlim := LpOrderIntervalClosed.aeInterval_of_tendsto (realUnit g e) hF
      (tendsto_realEuler g e ht f)
    filter_upwards [hlim, hone] with x hx hu
    exact ⟨hx.1, hx.2.trans_eq hu⟩

end NumStability.Geometry.Manifold.RiemannianHeatMarkov
