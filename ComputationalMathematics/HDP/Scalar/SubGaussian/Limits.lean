import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Exponential-square bounds under almost-everywhere limits

Compactness of a bounded sequence of centers and Fatou's lemma preserve a
common exponential-square bound. Intrinsic sub-Gaussian gauges yield actual
positive-scale exponential witnesses, and finite exponential lintegrals give
square-point bounds.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NumStability.HDP.Scalar.SubGaussian.Limits

/-- A bounded family of centering constants has a limiting center preserving
an actual common exponential-square bound under almost-everywhere convergence.
This is generic Fatou/compactness mathematics, not a Gaussian concentration premise. -/
theorem exists_center_of_ae_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (centers : ℕ → ℝ) (M K : ℝ)
    (hX : ∀ n, Measurable (X n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hcenters : ∀ n, centers n ∈ Icc (-M) M)
    (hbound : ∀ n, (∫⁻ ω, ENNReal.ofReal
        (Real.exp ((X n ω - centers n) ^ 2 / K ^ 2)) ∂μ) ≤ 2) :
    ∃ c ∈ Icc (-M) M, (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((Y ω - c) ^ 2 / K ^ 2)) ∂μ) ≤ 2 := by
  obtain ⟨c, hc, φ, hφ, hclim⟩ := isCompact_Icc.tendsto_subseq hcenters
  refine ⟨c, hc, ?_⟩
  let F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp ((Y ω - c) ^ 2 / K ^ 2))
  let G : ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal
    (Real.exp ((X (φ j) ω - centers (φ j)) ^ 2 / K ^ 2))
  have hGmeas : ∀ j, Measurable (G j) := by
    intro j
    dsimp [G]
    fun_prop
  have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun j => G j ω) atTop (𝓝 (F ω)) := by
    filter_upwards [hlim] with ω hω
    have hreal := (((hω.comp hφ.tendsto_atTop).sub hclim).pow 2).div_const (K ^ 2)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp hreal)
  have heq : (fun ω => liminf (fun j => G j ω) atTop) =ᵐ[μ] F := by
    filter_upwards [hpoint] with ω hω
    exact hω.liminf_eq
  change (∫⁻ ω, F ω ∂μ) ≤ 2
  calc
    (∫⁻ ω, F ω ∂μ) = ∫⁻ ω, liminf (fun j => G j ω) atTop ∂μ :=
      lintegral_congr_ae heq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, G j ω ∂μ) atTop := lintegral_liminf_le hGmeas
    _ ≤ 2 := Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall (fun j => hbound (φ j)))

/-- An upper gauge bound yields an actual square-exponential witness at twice
that positive scale, including zero-gauge variables. -/
@[nolint unusedArguments]
theorem lintegral_exp_square_of_gauge_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (R : ℝ) (hR : 0<R) (hg : PsiTwoNorm μ X ≤ ENNReal.ofReal R) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω)^2/(2*R)^2)) ∂μ) ≤ 2 := by
  have hlt : PsiTwoGauge μ X < ENNReal.ofReal (2*R) :=
    hg.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨s, hs, hsu⟩ := sInf_lt_iff.mp hlt
  have had := psiTwoAdmissible_mono hs hsu.le
    (show ENNReal.ofReal (2*R) ≠ 0 by positivity) ENNReal.ofReal_ne_top
  have hInt : Integrable (fun ω => Real.exp ((X ω)^2/(2*R)^2)) μ := by
    simpa only [ENNReal.toReal_ofReal (show 0≤2*R by positivity)] using had.2.2.2.1
  have hbound : (∫ ω, Real.exp ((X ω)^2/(2*R)^2) ∂μ) ≤ 2 := by
    simpa only [ENNReal.toReal_ofReal (show 0≤2*R by positivity)] using had.2.2.2.2
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ (fun ω => (Real.exp_pos _).le))]
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hbound

/-- A finite exponential-square lintegral is an actual square-point witness. -/
theorem squarePoint_of_lintegral_exp_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (K : ℝ) (hX : Measurable X) (hK : 0<K)
    (hb : (∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω)^2/K^2)) ∂μ) ≤ 2) :
    SubGaussianSquarePoint μ X K := by
  have hmeas : Measurable (fun ω => Real.exp ((X ω)^2/K^2)) := by fun_prop
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => Real.exp ((X ω)^2/K^2)) := ae_of_all _ (fun ω => (Real.exp_pos _).le)
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnonneg).mp
    (ne_of_lt (hb.trans_lt (by norm_num)))
  refine ⟨hX,hK,hInt,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  have h := ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞) ≠ ∞) hb
  simpa only [ENNReal.toReal_ofNat] using h

end NumStability.HDP.Scalar.SubGaussian.Limits
