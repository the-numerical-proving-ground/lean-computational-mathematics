import ComputationalMathematics.HDP.Scalar.SubGaussianDomination
import Mathlib.Probability.HasLaw

/-! # The intrinsic sub-Gaussian gauge under a change of probability space -/
noncomputable section
namespace NumStability.HDP.Scalar.SubGaussian
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The existing intrinsic gauge is unchanged under a measurable realization of a law. -/
theorem psiTwoNorm_comp_hasLaw {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} {P : Measure Ω} {X : Ω → α} (hX : Measurable X)
    (hLaw : HasLaw X μ P) {f : α → ℝ} (hf : Measurable f) :
    PsiTwoNorm P (fun ω => f (X ω)) = PsiTwoNorm μ f := by
  have hfLaw : HasLaw f (μ.map f) μ := ⟨hf.aemeasurable, rfl⟩
  exact psiTwoNorm_eq_of_sameLaw (hf.comp hX) hf (hfLaw.fun_comp hLaw) hfLaw

end NumStability.HDP.Scalar.SubGaussian
