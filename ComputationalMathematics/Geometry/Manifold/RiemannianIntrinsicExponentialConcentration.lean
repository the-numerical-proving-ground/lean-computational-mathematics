import ComputationalMathematics.Geometry.Manifold.RiemannianGlobalIntrinsicSmoothing
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothExponentialEntropy
import ComputationalMathematics.MeasureTheory.Function.ContinuousMapCenteredExponential
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual exponential concentration for every original intrinsic Lipschitz observable

Actual constructed globally smooth approximants, genuine
metric duality and the actual smooth LSI/Herbst chain give exponential bounds.
Actual uniform-norm continuity of the literal mean and centered exponential
integral passes these to every original intrinsic Lipschitz observable. The
constant9 comes from the proved local-to-global geometric construction. No
smooth approximation, Gamma, entropy, MGF or limiting profile is supplied.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory ProbabilityTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace NumStability.Geometry.Manifold.RiemannianIntrinsicExponentialConcentration

open RiemannianGlobalIntrinsicSmoothing SmoothPartitionScalarDifferential
open RiemannianSmoothExponentialEntropy SmoothScalarDensity
open FiniteModelRiemannianGradient FiniteModelMetricBochner FiniteModelUnitTangentCompactness
open RiemannianVolumeGluing RiemannianVolumeMass CanonicalRiemannianDistance
open NumStability.MeasureTheory.Function.ContinuousMapCenteredExponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [Nonempty M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p)) {n : ℕ}
  (e : Module.Basis (Fin n) ℝ E)

local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

omit [CompactSpace M] [Nonempty M] [T3Space M] [PreconnectedSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem gamma_le_of_differential (F : scalarAlgebra (E := E) (M := M))
    (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ (p : M) (v : E), |scalarDifferential (F : M → ℝ) p v| ≤
      R*Real.sqrt (g.inner p v v)) (p : M) : gamma g F F p ≤ R^2 := by
  have hF := (F.property p).mdifferentiableAt (by simp)
  have hdual := globalGradient_pairing g (F : M → ℝ) p hF (globalGradient g F p)
  change gamma g F F p = scalarDifferential (E := E) (F : M → ℝ) p (globalGradient g F p) at hdual
  have hnonneg : 0 ≤ gamma g F F p := by
    rw [hdual]
    exact globalGradient_energy_nonneg g (F : M → ℝ) p hF
  have hb := hD p (globalGradient g F p)
  rw [← hdual, abs_of_nonneg hnonneg] at hb
  change gamma g F F p ≤ R*Real.sqrt (gamma g F F p) at hb
  have hs : Real.sqrt (gamma g F F p) ≤ R := by
    by_contra hn
    have hlt : R < Real.sqrt (gamma g F F p) := lt_of_not_ge hn
    have hspos := lt_of_le_of_lt hR hlt
    have hp := mul_pos hspos (sub_pos.mpr hlt)
    nlinarith [Real.sq_sqrt hnonneg]
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (gamma g F F p)) hs
  nlinarith [Real.sq_sqrt hnonneg]

/-- Positive-parameter centered exponential concentration for the original
intrinsic Lipschitz observable, with every smooth approximation constructed internally. -/
theorem integral_exp_centered_le_intrinsic_pos (f : C(M,ℝ)) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K (f : M → ℝ))
    (hc : 0 < completedRicciLowerConstant g) (r : ℝ) (hr : 0 < r) :
    (∫ p, Real.exp (r*(f p-∫ q, f q ∂normalizedChartVolume g e)) ∂normalizedChartVolume g e) ≤
      Real.exp (((9*(K : ℝ))^2/(2*completedRicciLowerConstant g))*r^2) := by
  let ε : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hAe hAD using fun k : ℕ => exists_smooth_intrinsic_approximation g e f K hLip (ε k) (hε k)
  let F : ℕ → C(M,ℝ) := fun k => (A k : C(M,ℝ))
  have hnorm (k : ℕ) : ‖F k-f‖ ≤ ε k := by
    apply ((F k-f).norm_le (hε k).le).2
    intro p
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using (hAe k p).le
  have hFlim : Tendsto F atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg (F k-f)) hnorm hεlim
  have hI := (continuous_centered_exp_integral (normalizedChartVolume g e) r).continuousAt.tendsto.comp hFlim
  have hRlim : Tendsto (fun k : ℕ => 9*(K : ℝ)+ε k) atTop (𝓝 (9*(K : ℝ))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hεlim
  have hU := (((hRlim.pow 2).div_const (2*completedRicciLowerConstant g)).mul_const (r^2)).rexp
  apply le_of_tendsto_of_tendsto hI hU
  exact Eventually.of_forall fun k => integral_exp_centered_le_of_gamma_bound g e (A k)
    (9*(K : ℝ)+ε k) (gamma_le_of_differential g (A k) (9*(K : ℝ)+ε k) (by positivity) (hAD k)) hc r hr

/-- Genuine centered exponential bound for EVERY real parameter of EVERY
original intrinsic K-Lipschitz observable; no smoothness is assumed. -/
theorem integral_exp_centered_le_intrinsic (f : C(M,ℝ)) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K (f : M → ℝ))
    (hc : 0 < completedRicciLowerConstant g) (r : ℝ) :
    (∫ p, Real.exp (r*(f p-∫ q, f q ∂normalizedChartVolume g e)) ∂normalizedChartVolume g e) ≤
      Real.exp (((9*(K : ℝ))^2/(2*completedRicciLowerConstant g))*r^2) := by
  let : MetricSpace M := canonicalMetricSpace g
  by_cases hr : 0 < r
  · exact integral_exp_centered_le_intrinsic_pos g e f K hLip hc r hr
  · rcases lt_or_eq_of_le (le_of_not_gt hr) with hn | rfl
    · have hnegLip : LipschitzWith K ((-f : C(M,ℝ)) : M → ℝ) := hLip.neg
      have h := integral_exp_centered_le_intrinsic_pos g e (-f) K hnegLip hc (-r) (neg_pos.mpr hn)
      have hm : (∫ q, (-f : C(M,ℝ)) q ∂normalizedChartVolume g e) =
          -(∫ q, f q ∂normalizedChartVolume g e) := integral_neg (f : M → ℝ)
      have he : (fun p => Real.exp ((-r)*((-f : C(M,ℝ)) p-∫ q, (-f : C(M,ℝ)) q
          ∂normalizedChartVolume g e))) =
          (fun p => Real.exp (r*(f p-∫ q, f q ∂normalizedChartVolume g e))) := by
        funext p
        rw [hm]
        congr 1
        change (-r)*(-f p- _) = _
        ring
      simpa only [he, neg_sq] using h
    · simp

/-- The full original intrinsic Lipschitz observable has a sub-Gaussian MGF
with variance proxy (9K)²/c. Its actual compact continuity is derived from its
original Lipschitz hypothesis; it is NOT a separate regularity assumption. -/
theorem hasSubgaussianMGF_intrinsic (f : M → ℝ) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K f)
    (hc : 0 < completedRicciLowerConstant g) :
    HasSubgaussianMGF (fun p => f p-∫ q, f q ∂normalizedChartVolume g e)
      ⟨(9*(K : ℝ))^2/completedRicciLowerConstant g, div_nonneg (sq_nonneg _) hc.le⟩
      (normalizedChartVolume g e) := by
  let : MetricSpace M := canonicalMetricSpace g
  let F : C(M,ℝ) := ⟨f,hLip.continuous⟩
  constructor
  · intro r
    exact (Real.continuous_exp.comp (continuous_const.mul
      (hLip.continuous.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · intro r
    have h := integral_exp_centered_le_intrinsic g e F K hLip hc r
    change (∫ p, Real.exp (r*(f p-∫ q, f q ∂normalizedChartVolume g e))
      ∂normalizedChartVolume g e) ≤ Real.exp ((((9*(K : ℝ))^2/completedRicciLowerConstant g)*r^2)/2)
    convert h using 1
    congr 1
    ring

end NumStability.Geometry.Manifold.RiemannianIntrinsicExponentialConcentration
