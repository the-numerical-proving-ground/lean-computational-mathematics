import ComputationalMathematics.Source.Probability.SubGaussianBounds.SubGaussianProductBound.Signature

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar

/-- the product of two sub-gaussian random variables is
sub-exponential, with the displayed product bound on the gauges. -/
theorem sub_gaussian_product_bound_exact :
    ∀ {Omega : Type*} [MeasurableSpace Omega]
      {mu : Measure Omega} [IsProbabilityMeasure mu] {X Y : Omega -> Real},
      SubGaussian.PsiTwoGauge mu X < (⊤ : ENNReal) ->
        SubGaussian.PsiTwoGauge mu Y < (⊤ : ENNReal) ->
          SubExponential.PsiOneGauge mu (fun omega => X omega * Y omega) < (⊤ : ENNReal) ∧
            SubExponential.PsiOneGauge mu (fun omega => X omega * Y omega) ≤
              SubGaussian.PsiTwoGauge mu X * SubGaussian.PsiTwoGauge mu Y := by
  intro Omega _ mu _ X Y hX hY
  exact subgaussian_product_psi_one_bound hX hY

theorem sub_gaussian_product_bound_contract :
    sub_gaussian_product_bound_contract_type :=
  sub_gaussian_product_bound_exact

end NumStability.HDP.Contract
