import ComputationalMathematics.Source.Probability.SubGaussianBounds.CenteredSubGaussianNorm.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

/-! the `ψ₂` triangle inequality applied to centering. -/
theorem centered_sub_gaussian_norm
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ}
    (_hSub : NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ X) :
    NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
        (fun ω => X ω - ∫ x, X x ∂μ) ≤
      NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ X +
        NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
          (fun _ : Ω => ∫ x, X x ∂μ) := by
  let m : ℝ := ∫ x, X x ∂μ
  calc
    NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
        (fun ω => X ω - ∫ x, X x ∂μ) =
        NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ
          (fun ω => X ω + -m) := by simp [m,
            NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm, sub_eq_add_neg]
    _ ≤ NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ X +
        NumStability.HDP.Scalar.SubGaussian.PsiTwoGauge μ
          (fun _ : Ω => -m) :=
      NumStability.HDP.Scalar.SubGaussian.psiTwoGauge_add_le
    _ = NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ X +
        NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
          (fun _ : Ω => ∫ x, X x ∂μ) := by
      rw [NumStability.HDP.Scalar.SubGaussian.psiTwoGauge_neg
        (μ := μ) (X := fun _ : Ω => m)]
      rfl

theorem centered_sub_gaussian_norm_contract : centered_sub_gaussian_norm_contract_type := by
  exact fun _hSub => centered_sub_gaussian_norm _hSub

end NumStability.HDP.Contract
