import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubGaussianProductPsiOneBound.Signature

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar

/-- after normalizing both `psi_2` scales to one, both
quadratic exponential moments are at most two. -/
theorem sub_gaussian_product_psi_one_bound_exact :
    ∀ {Omega : Type*} [MeasurableSpace Omega]
      {mu : Measure Omega} [IsProbabilityMeasure mu] {X Y : Omega -> Real},
      SubGaussian.IsSubGaussian mu X ->
        SubGaussian.IsSubGaussian mu Y ->
          SubGaussian.PsiTwoNorm mu X = 1 ->
            SubGaussian.PsiTwoNorm mu Y = 1 ->
              (∫ omega, Real.exp (X omega ^ 2) ∂mu) ≤ 2 ∧
                (∫ omega, Real.exp (Y omega ^ 2) ∂mu) ≤ 2 := by
  intro Omega _ mu _ X Y hXSub hYSub hXNorm hYNorm
  have hXFinite : SubGaussian.PsiTwoGauge mu X < (⊤ : ENNReal) := by
    simpa [SubGaussian.PsiTwoNorm] using
      (SubGaussian.isSubGaussian_iff_psiTwoNorm_finite
        (μ := mu) (X := X)).mp hXSub
  have hYFinite : SubGaussian.PsiTwoGauge mu Y < (⊤ : ENNReal) := by
    simpa [SubGaussian.PsiTwoNorm] using
      (SubGaussian.isSubGaussian_iff_psiTwoNorm_finite
        (μ := mu) (X := Y)).mp hYSub
  have hXGauge : SubGaussian.PsiTwoGauge mu X = 1 := by
    simpa [SubGaussian.PsiTwoNorm] using hXNorm
  have hYGauge : SubGaussian.PsiTwoGauge mu Y = 1 := by
    simpa [SubGaussian.PsiTwoNorm] using hYNorm
  have hXMoment := SubGaussian.psiTwoGauge_squareMoment hXSub.1 hXFinite
  have hYMoment := SubGaussian.psiTwoGauge_squareMoment hYSub.1 hYFinite
  exact ⟨by simpa [hXGauge] using hXMoment.2,
    by simpa [hYGauge] using hYMoment.2⟩

theorem sub_gaussian_product_psi_one_bound_contract :
    sub_gaussian_product_psi_one_bound_contract_type :=
  sub_gaussian_product_psi_one_bound_exact

end NumStability.HDP.Contract
