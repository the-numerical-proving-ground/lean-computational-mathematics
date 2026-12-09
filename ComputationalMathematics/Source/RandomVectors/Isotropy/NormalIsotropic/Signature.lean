import ComputationalMathematics.HDP.Vector.Gaussian

/-! Frozen contract signature for standard-normal isotropy in. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def normal_isotropic__contract_type : Prop :=
  ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin n → Ω → ℝ),
      NumStability.HDP.Vector.Gaussian.IsStandardNormal μ X →
        NumStability.HDP.Vector.Isotropy.IsIsotropic μ X


end NumStability.HDP.Contract
