import ComputationalMathematics.HDP.Vector.Gaussian
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! # Operator-norm control of Gaussian linear images -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace NumStability.HDP.Vector.Gaussian
open NumStability.HDP.Scalar.SubGaussian

/-- Every linear image of a standard Gaussian is integrable with mean zero and actual centered gauge at most twice the operator norm, including zero maps and dimension zero. -/
theorem linear_image_gauge
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ)
    (hMeas : ∀ i, Measurable (X i)) (hX : IsStandardNormal P X)
    (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    Integrable (fun ω => f (WithLp.toLp 2 (fun i => X i ω))) P ∧
      (∫ ω, f (WithLp.toLp 2 (fun i => X i ω)) ∂P) = 0 ∧
      PsiTwoGauge P (fun ω => f (WithLp.toLp 2 (fun i => X i ω)) -
        ∫ z, f (WithLp.toLp 2 (fun i => X i z)) ∂P) ≤
        ENNReal.ofReal (2 * ‖f.toContinuousLinearMap‖) := by
  let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    f.toContinuousLinearMap
  have hu (x : EuclideanSpace ℝ (Fin n)) : f x = ∑ i, x i * u i := by
    change f.toContinuousLinearMap x = _
    rw [← InnerProductSpace.toDual_symm_apply]
    change inner ℝ u x = _
    rfl
  have hnu : ‖u‖ = ‖f.toContinuousLinearMap‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _
  obtain ⟨hIndep, hLaw⟩ := isStandardNormal_iff_iIndepFun_hasLaw.mp hX
  have hl : HasLaw (fun ω => f (WithLp.toLp 2 (fun i => X i ω)))
      (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) P := by
    have h := independentGaussianWeightedSumLaw (fun i => u i) hLaw hIndep
    convert h using 1
    · ext ω
      rw [hu]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    · congr 1
      apply NNReal.eq
      simp only [NNReal.coe_sum, mul_one]
      change ‖u‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.toNNReal_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have hInt := hl.hasGaussianLaw.integrable
  have hm : (∫ ω, f (WithLp.toLp 2 (fun i => X i ω)) ∂P) = 0 := by
    rw [hl.integral_eq, integral_id_gaussianReal]
  refine ⟨hInt, hm, ?_⟩
  rw [hm]
  simp only [sub_zero]
  have hYm : Measurable (fun ω => f (WithLp.toLp 2 (fun i => X i ω))) :=
    f.toContinuousLinearMap.continuous.measurable.comp
      ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval hMeas))
  have he := psiTwoNorm_comp_hasLaw hYm hl measurable_id
  change PsiTwoGauge P (fun ω => f (WithLp.toLp 2 (fun i => X i ω))) =
    PsiTwoGauge (gaussianReal 0 ⟨‖u‖ ^ 2, sq_nonneg _⟩) id at he
  rw [he, ← hnu]
  exact gaussianPsiTwoGauge_le_two_mul.2 ‖u‖ (norm_nonneg u)

end NumStability.HDP.Vector.Gaussian
