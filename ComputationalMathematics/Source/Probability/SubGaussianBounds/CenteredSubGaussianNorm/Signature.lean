import ComputationalMathematics.HDP.Scalar.SubGaussian

/-!
# Frozen contract signature for

This file is intentionally proof-free.  The stable source alias is checked
against this exact triangle-inequality proposition by the contract wrapper.
-/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

def centered_sub_gaussian_norm_contract_type : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ},
    NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ X →
      NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
          (fun ω => X ω - ∫ x, X x ∂μ) ≤
        NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ X +
          NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
            (fun _ : Ω => ∫ x, X x ∂μ)

end NumStability.HDP.Contract
