import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Centered sub-Gaussian MGFs control the intrinsic psi2 norm

An actual centered `HasSubgaussianMGF` bound controls the existing extended
`PsiTwoNorm`, including the zero-proxy case. This module imports the scalar
basic API directly rather than the compatibility aggregate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace NumStability.HDP.Scalar.SubGaussian

/-- An actual centered MGF bound controls the existing intrinsic norm, including zero proxy. -/
theorem psiTwoNorm_le_of_centered_mgf
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (hX : Measurable X)
    (h : HasSubgaussianMGF X c μ) (hm : (∫ ω, X ω ∂μ) = 0) :
    PsiTwoNorm μ X ≤ ENNReal.ofReal ((4096 * Real.exp 1) * Real.sqrt (c : ℝ)) := by
  by_cases hc : c = 0
  · subst c
    have hae : X =ᵐ[μ] (fun _ => (0 : ℝ)) := h.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hg := psiTwoGauge_ae_congr hX measurable_const hae
    rw [psiTwoGauge_zero] at hg
    simpa only [PsiTwoNorm, hg, NNReal.coe_zero, Real.sqrt_zero, mul_zero,
      ENNReal.ofReal_zero] using (le_refl (0 : ENNReal))
  · have hcpos : 0 < (c : ℝ) := by exact_mod_cast (bot_lt_iff_ne_bot.mpr hc)
    have hK : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2 hcpos
    have hp : SubGaussianProperty μ X .linearMGF (Real.sqrt (c : ℝ)) := by
      refine ⟨hX, hK, h.integrable, hm, ?_⟩
      intro t
      refine ⟨h.integrable_exp_mul t, ?_⟩
      have hb := h.mgf_le t
      change (∫ ω, Real.exp (t * X ω) ∂μ) ≤ _ at hb
      apply hb.trans (Real.exp_le_exp.2 ?_)
      rw [Real.sq_sqrt (show (0 : ℝ) ≤ (c : ℝ) from c.property)]
      nlinarith [sq_nonneg t, c.property, mul_nonneg c.property (sq_nonneg t)]
    exact psiTwoGauge_le_of_property .linearMGF hK hp

end NumStability.HDP.Scalar.SubGaussian
