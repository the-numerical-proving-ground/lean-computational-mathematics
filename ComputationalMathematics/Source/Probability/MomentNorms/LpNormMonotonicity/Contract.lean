import ComputationalMathematics.HDP.Scalar.Preliminaries.Basic

/-! contracts for the equation, including its printed
zero-exponent obstruction and the corrected positive-exponent theorem. -/

namespace NumStability.HDP.Contract

open MeasureTheory
open NumStability.HDP.Scalar.Preliminaries

/-! Compatibility aliases for the original corrected surface. -/
theorem lp_monotone
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {p q : ENNReal}
    (hpq : p ≤ q) (hX : AEStronglyMeasurable X μ) :
    eLpNorm X p μ ≤ eLpNorm X q μ :=
  lpNormMonoProbability hpq hX

theorem lp_monotone_zero :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ},
      AEStronglyMeasurable X μ → eLpNorm X 0 μ = 0 :=
  fun {_} {_} {_} => lpNormExponentZero

/-- The printed finite-`p` formula uses the exponent `1 / p`; at the stated
endpoint `p = 0`, no real reciprocal can satisfy its defining equation. -/
theorem lp_norm_monotonicity_source_obstruction :
    ¬ ∃ r : ℝ, (0 : ℝ) * r = 1 := by
  norm_num

/-- For an almost-everywhere strongly measurable function, Mathlib's
`eLpNorm` zero-exponent branch evaluates to zero;
this records the available model without identifying it with the statement
undefined `1 / 0` formula. -/
theorem lp_norm_monotonicity_zero_model
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    eLpNorm X 0 μ = 0 :=
  lpNormExponentZero hX

/-- Corrected form of the equation: on a probability space, the extended
`L^p` norm is monotone for nonzero exponents, including the `q = ∞` endpoint. -/
theorem lp_norm_monotonicity_corrected
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {p q : ENNReal}
    (_hp : p ≠ 0) (hpq : p ≤ q)
    (hX : AEStronglyMeasurable X μ) :
    eLpNorm X p μ ≤ eLpNorm X q μ :=
  lpNormMonoProbability hpq hX

end NumStability.HDP.Contract
