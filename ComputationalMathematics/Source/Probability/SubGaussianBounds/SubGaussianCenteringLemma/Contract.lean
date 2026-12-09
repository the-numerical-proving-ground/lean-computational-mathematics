import ComputationalMathematics.Source.Probability.SubGaussianBounds.SubGaussianCenteringLemma.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussianCentering

/-! Stable contract module for the sub-Gaussian centering lemma. -/

namespace NumStability.HDP.Contract

open MeasureTheory

/-! Exact alias for. The older
`centered_subgaussian_gauge_bound` declaration remains in `Scalar.SubGaussian` as a
compatibility theorem for callers using an arbitrary property witness. -/
theorem sub_gaussian_centering_lemma_exact :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        {μ : Measure Ω} [IsProbabilityMeasure μ]
        {X : Ω → ℝ},
        NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ X →
          NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ
              (fun ω => X ω - ∫ x, X x ∂μ) ∧
          NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
              (fun ω => X ω - ∫ x, X x ∂μ) ≤
            ENNReal.ofReal C *
              NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ X :=
  NumStability.HDP.Scalar.SubGaussian.centeredSubGaussianPsiTwoNorm_uniform

theorem sub_gaussian_centering_lemma_contract
    : sub_gaussian_centering_lemma_contract_type := by
  exact sub_gaussian_centering_lemma_exact

end NumStability.HDP.Contract
