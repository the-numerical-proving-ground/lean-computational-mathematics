import ComputationalMathematics.Source.Probability.Inequalities.CenteredL2Norm.Signature
import ComputationalMathematics.HDP.Scalar.Preliminaries

/-! Stable contract module for the `L²` centering inequality. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

/-- subtracting the expectation cannot increase the `L²`
seminorm of a square-integrable real random variable. -/
theorem centered_l2_norm
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    eLpNorm (fun ω => X ω - ∫ x, X x ∂μ) 2 μ ≤ eLpNorm X 2 μ :=
  NumStability.HDP.Scalar.Preliminaries.centered_eLpNorm_two_le hX

theorem centered_l2_norm_contract : centered_l2_norm_contract_type := by
  intro Ω instΩ μ instμ X hX
  exact centered_l2_norm hX

end NumStability.HDP.Contract
