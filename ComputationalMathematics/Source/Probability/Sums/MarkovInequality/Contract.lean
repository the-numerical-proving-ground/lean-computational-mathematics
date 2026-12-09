import ComputationalMathematics.HDP.Scalar.Preliminaries

/-! Stable forwarding declaration for Markov's inequality. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

theorem markov_inequality
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {t : ℝ} (ht : 0 < t) :
    μ (X ⁻¹' Set.Ici t) ≤
      (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) / ENNReal.ofReal t :=
  NumStability.HDP.Scalar.Preliminaries.markovInequalityExtended hX hNonneg ht

end NumStability.HDP.Contract
