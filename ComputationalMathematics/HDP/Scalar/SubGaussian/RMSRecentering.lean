import ComputationalMathematics.HDP.Scalar.SubGaussianCentering
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Sub-Gaussian concentration around a root second moment

Positive-scale gauge-to-tail adapter and nonnegative RMS recentering; no sphere or matrix dependencies.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
namespace NumStability.HDP.Scalar.SubGaussian

/-- A positive upper bound on the actual gauge gives the usual tail with
that explicit upper scale, including zero-gauge variables. -/
lemma tail_of_gauge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {K : ℝ} (hK : 0 < K) (hGauge : PsiTwoGauge μ X ≤ ENNReal.ofReal K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | |X ω| ≥ t} ≤ 2 * Real.exp (-t^2 / (2*K)^2) := by
  have hlt : PsiTwoGauge μ X < ENNReal.ofReal (2*K) :=
    hGauge.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨s, hs, hsu⟩ := sInf_lt_iff.mp hlt
  have had := psiTwoAdmissible_mono hs hsu.le
    (show ENNReal.ofReal (2*K) ≠ 0 by positivity) ENNReal.ofReal_ne_top
  have hpoint : SubGaussianSquarePoint μ X (2*K) := by
    refine ⟨had.1, by positivity, ?_, ?_⟩
    · simpa only [ENNReal.toReal_ofReal (show 0 ≤ 2*K by positivity)] using had.2.2.2.1
    · simpa only [ENNReal.toReal_ofReal (show 0 ≤ 2*K by positivity)] using had.2.2.2.2
  exact squareMGFToTail hpoint.1 hpoint.2.1 ⟨hpoint.2.2.1,hpoint.2.2.2⟩ ht

/-- Mean-centered sub-Gaussian concentration recenters at the actual root
second moment, with one explicit universal enlargement of its scale. -/
theorem rms_recenter_gauge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f)
    (hSqInt : Integrable (fun ω => f ω ^ 2) μ)
    (hNonneg : ∀ ω, 0 ≤ f ω) {K : ℝ} (hK : 0 < K)
    (hGauge : PsiTwoGauge μ (fun ω => f ω - ∫ y, f y ∂μ) ≤ ENNReal.ofReal K) :
    PsiTwoGauge μ (fun ω => f ω - Real.sqrt (∫ y, f y ^ 2 ∂μ)) ≤
      ENNReal.ofReal ((1 + 64 * Real.exp 1) * K) := by
  let a := ∫ y, f y ∂μ
  let M := ∫ y, f y ^ 2 ∂μ
  let σ := Real.sqrt M
  let g : Ω → ℝ := fun ω => f ω-a
  let B := 32 * Real.exp 1 * K
  have hg : Measurable g := hf.sub measurable_const
  have hFinite : PsiTwoGauge μ g < ∞ := hGauge.trans_lt ENNReal.ofReal_lt_top
  have hMoment := (psiTwoGaugeToLpMomentGrowth hg hFinite).2 2 (by norm_num)
  have hMoment' : Integrable (fun ω => g ω ^ 2) μ ∧
      (∫ ω, g ω ^ 2 ∂μ) ≤
        (16 * Real.exp 1 * (PsiTwoGauge μ g).toReal * Real.sqrt 2) ^ 2 := by
    simpa only [Real.rpow_two, sq_abs] using hMoment
  have hReal : (PsiTwoGauge μ g).toReal ≤ K := by
    simpa only [ENNReal.toReal_ofReal hK.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hGauge
  have hB : 0 < B := by dsimp [B]; positivity
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hSecond : (∫ ω, g ω ^ 2 ∂μ) ≤ B^2 := by
    refine hMoment'.2.trans ?_
    apply pow_le_pow_left₀ (by positivity)
    calc
      16 * Real.exp 1 * (PsiTwoGauge μ g).toReal * Real.sqrt 2 ≤
        16 * Real.exp 1 * K * 2 := by gcongr
      _ = B := by dsimp [B]; ring
  have hL2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hSqInt
  have hvar : (∫ ω, g ω ^ 2 ∂μ) = M-a^2 := by
    change (∫ ω, (f ω-∫ y,f y ∂μ)^2 ∂μ) = _
    rw [← variance_eq_integral hf.aemeasurable, variance_eq_sub hL2]
    rfl
  have ha : 0 ≤ a := integral_nonneg hNonneg
  have hM : 0 ≤ M := integral_nonneg (fun ω => sq_nonneg (f ω))
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσsq : σ^2=M := Real.sq_sqrt hM
  have hvarNonneg : 0 ≤ M-a^2 := by
    rw [← hvar]
    exact integral_nonneg (fun ω => sq_nonneg (g ω))
  have haσ : a ≤ σ := by nlinarith
  have hdiff : 0 ≤ σ-a := sub_nonneg.mpr haσ
  have hdiffSq : (σ-a)^2 ≤ B^2 := by
    rw [hvar] at hSecond
    nlinarith [mul_nonneg ha hdiff]
  have hdiffLe : σ-a ≤ B := by nlinarith
  have habs : |a-σ| ≤ B := by rw [abs_of_nonpos (sub_nonpos.mpr haσ)]; linarith
  have hconst := psiTwoGauge_const_le_two_mul_abs (Ω := Ω) (μ := μ) (a-σ)
  calc
    PsiTwoGauge μ (fun ω => f ω-Real.sqrt (∫ y,f y^2 ∂μ)) =
        PsiTwoGauge μ (fun ω => g ω+(a-σ)) := by
      congr 1
      funext ω
      dsimp [g,σ,M]
      ring
    _ ≤ PsiTwoGauge μ g + PsiTwoGauge μ (fun _ : Ω => a-σ) := psiTwoGauge_add_le
    _ ≤ ENNReal.ofReal K + ENNReal.ofReal (2*|a-σ|) := add_le_add hGauge hconst
    _ ≤ ENNReal.ofReal K + ENNReal.ofReal (2*B) := by gcongr
    _ = ENNReal.ofReal (K+2*B) := by rw [ENNReal.ofReal_add hK.le (by positivity)]
    _ = ENNReal.ofReal ((1+64*Real.exp 1)*K) := by congr 1; dsimp [B]; ring

end NumStability.HDP.Scalar.SubGaussian

end
