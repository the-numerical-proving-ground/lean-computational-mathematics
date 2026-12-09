import ComputationalMathematics.Source.Probability.SubGaussianBounds.SubGaussianSquareEquivalence.Signature

/-! Stable source contract for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar

/-- squaring identifies sub-gaussian variables with
sub-exponential variables and squares the corresponding Orlicz gauge. -/
theorem sub_gaussian_square_equivalence_exact :
    ∀ {Omega : Type*} [MeasurableSpace Omega]
      {mu : Measure Omega} [IsProbabilityMeasure mu] {X : Omega -> Real},
      Measurable X ->
        (SubExponential.PsiOneGauge mu (fun omega => X omega ^ 2) < (⊤ : ENNReal) ↔
            SubGaussian.PsiTwoGauge mu X < (⊤ : ENNReal)) ∧
          SubExponential.PsiOneGauge mu (fun omega => X omega ^ 2) =
            SubGaussian.PsiTwoGauge mu X ^ 2 := by
  intro Omega _ mu _ X hX
  exact square_subexponential_iff_subgaussian hX

theorem sub_gaussian_square_equivalence_contract :
    sub_gaussian_square_equivalence_contract_type :=
  sub_gaussian_square_equivalence_exact

end NumStability.HDP.Contract
