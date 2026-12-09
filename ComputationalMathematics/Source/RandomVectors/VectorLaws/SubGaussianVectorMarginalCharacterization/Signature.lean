import ComputationalMathematics.HDP.Vector.SubGaussian

/-! Frozen contract signature for. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def sub_gaussian_vector_marginal_characterization_contract_type : Prop :=
  ∀ {n : ℕ} [Nonempty (Fin n)]
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → ℝ),
    (NumStability.HDP.Vector.SubGaussian.IsSubGaussian μ X ↔
      ∀ u : Fin n → ℝ,
        NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ
          (NumStability.HDP.Vector.linearMarginal X u)) ∧
    NumStability.HDP.Vector.SubGaussian.PsiTwoNorm μ X =
      ⨆ u : NumStability.HDP.Vector.SubGaussian.UnitDirection n,
        NumStability.HDP.Scalar.SubGaussian.PsiTwoNorm μ
          (NumStability.HDP.Vector.linearMarginal X u.1)


end NumStability.HDP.Contract
