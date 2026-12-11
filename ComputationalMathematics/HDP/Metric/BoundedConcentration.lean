import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Genuine diameter concentration for arbitrary measurable realizations

A Lipschitz observable on an actual bounded-diameter metric space has a
bounded centered value. The literal exponential-square expectation gives
its psi-two bound, including zero Lipschitz constant. No distributional
comparison or concentration profile is supplied as a hypothesis.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace NumStability.HDP.Metric.BoundedConcentration
open NumStability.HDP.Scalar.SubGaussian

variable {M Ω : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [MeasurableSpace Ω]

/-- Every actual bounded-diameter metric space gives the genuine centered
gauge bound for every measurable realization, with no law restriction. -/
theorem centered_psiTwo_of_diameter (D : ℝ) (hD : 0 < D)
    (hdiam : ∀ x y : M, dist x y ≤ D) (K : ℝ≥0) (f : M → ℝ) (hf : LipschitzWith K f)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → M) (hX : Measurable X) :
    Integrable (fun o => f (X o)) P ∧
      IsSubGaussian P (fun o => f (X o) - ∫ z, f (X z) ∂P) ∧
      PsiTwoNorm P (fun o => f (X o) - ∫ z, f (X z) ∂P) ≤
        ENNReal.ofReal (2 * D * (K : ℝ)) := by
  let p : M := Classical.choice (inferInstance : Nonempty M)
  let Y : Ω → ℝ := fun o => f (X o)
  have hYm : Measurable Y := hf.continuous.measurable.comp hX
  have hosc (x y : M) : |f x - f y| ≤ D * (K : ℝ) := by
    calc
      _ = dist (f x) (f y) := (Real.dist_eq _ _).symm
      _ ≤ (K : ℝ) * dist x y := hf.dist_le_mul x y
      _ ≤ (K : ℝ) * D := mul_le_mul_of_nonneg_left (hdiam x y) K.coe_nonneg
      _ = _ := mul_comm _ _
  have hbound (o : Ω) : ‖Y o‖ ≤ |f p| + D * (K : ℝ) := by
    rw [Real.norm_eq_abs]
    calc
      _ = |(f (X o) - f p) + f p| := by dsimp only [Y]; congr 1; ring
      _ ≤ |f (X o) - f p| + |f p| := abs_add_le _ _
      _ ≤ D * (K : ℝ) + |f p| := add_le_add (hosc (X o) p) le_rfl
      _ = _ := add_comm _ _
  have hInt : Integrable Y P :=
    (integrable_const (|f p| + D * (K : ℝ))).mono' hYm.aestronglyMeasurable
      (Eventually.of_forall hbound)
  let Z : Ω → ℝ := fun o => Y o - ∫ z, Y z ∂P
  have hZm : Measurable Z := hYm.sub measurable_const
  have hcenter (o : Ω) : |Z o| ≤ D * (K : ℝ) := by
    have heq : Z o = ∫ z, Y o - Y z ∂P := by
      rw [integral_sub (integrable_const _) hInt]
      simp only [Z, integral_const, probReal_univ, one_smul]
    rw [heq, ← Real.norm_eq_abs]
    have hb : ∀ᵐ z ∂P, ‖Y o - Y z‖ ≤ D * (K : ℝ) := Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, Y] using hosc (X o) (X z))
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P) (f := fun z => Y o - Y z) hb
  have hGauge : PsiTwoNorm P Z ≤ ENNReal.ofReal (2 * D * (K : ℝ)) := by
    by_cases hz : K = 0
    · have hzero : Z = fun _ => 0 := by
        funext o
        have hb := hcenter o
        simp only [hz, NNReal.coe_zero, mul_zero] at hb
        exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
      rw [hzero]
      simp only [PsiTwoNorm, psiTwoGauge_zero, zero_le]
    · have hK : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have hscale : 0 < 2 * D * (K : ℝ) := by positivity
      have hpoint (o : Ω) : Real.exp (Z o ^ 2 / (2 * D * (K : ℝ)) ^ 2) ≤ 2 := by
        have hsq : Z o ^ 2 ≤ (D * (K : ℝ)) ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hD.le K.coe_nonneg)).mpr (hcenter o)
        have harg : Z o ^ 2 / (2 * D * (K : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) :=
          (div_le_iff₀ (sq_pos_of_pos hscale)).mpr (by nlinarith)
        calc
          _ ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr harg
          _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
          _ = _ := Real.exp_log (by norm_num)
      have hi : Integrable (fun o => Real.exp (Z o ^ 2 / (2 * D * (K : ℝ)) ^ 2)) P := by
        refine (integrable_const (2 : ℝ)).mono' (by fun_prop) ?_
        exact Eventually.of_forall (fun o => by
          simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hpoint o)
      apply psiTwoGauge_le_of_squarePoint
      refine ⟨hZm, hscale, hi, ?_⟩
      calc
        _ ≤ ∫ _o : Ω, (2 : ℝ) ∂P :=
          integral_mono_ae hi (integrable_const _) (Eventually.of_forall hpoint)
        _ = _ := by simp
  exact ⟨hInt, isSubGaussian_iff_psiTwoNorm_finite.mpr (hGauge.trans_lt ENNReal.ofReal_lt_top), hGauge⟩

end NumStability.HDP.Metric.BoundedConcentration
