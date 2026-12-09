import ComputationalMathematics.HDP.Vector.SubGaussianFinite

/-! Frozen contract signature for. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def finite_sub_gaussian_coordinates_contract_type : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [Nonempty (Fin n)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → ℝ},
    (∀ i, NumStability.HDP.Scalar.SubGaussian.IsSubGaussian μ (X i)) →
      NumStability.HDP.Vector.SubGaussian.IsSubGaussian μ X


end NumStability.HDP.Contract
