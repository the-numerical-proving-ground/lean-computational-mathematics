import ComputationalMathematics.HDP.Scalar.Preliminaries.Basic

/-!
Lp Normed Space specification interface.

The reusable producer owns Mathlib's representative seminorm, membership
predicate, and almost-everywhere quotient. This leaf owns the statement alias and
the displayed finite-exponent and essential-supremum endpoint formulas for
almost-everywhere strongly measurable representatives.

-/

namespace NumStability.HDP.Contract

open MeasureTheory

/-- Stable source-facing representative and quotient `L^p` interface. -/
noncomputable def lp_norm_space
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ENNReal) :
    NumStability.HDP.Scalar.Preliminaries.LpNormSpaceModelData μ p :=
  NumStability.HDP.Scalar.Preliminaries.lpNormSpaceModel μ p

/-- The finite positive-exponent formula for the extended `L^p` norm. -/
theorem lp_norm_finite_spec
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (p : ENNReal) (hp0 : p ≠ 0) (hpTop : p ≠ ⊤)
    (hX : AEStronglyMeasurable X μ) :
    eLpNorm X p μ =
      (∫⁻ ω, ‖X ω‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hX

/-- The `p = ∞` extension is the essential supremum of the pointwise norm. -/
theorem lp_norm_infty_spec
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ) :
    eLpNorm X (⊤ : ENNReal) μ = eLpNormEssSup X μ := by
  exact eLpNorm_exponent_top hX

/-- The two displayed `L^p` norm clauses, packaged for a single source audit. -/
theorem lp_norm_spec
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ) :
    (∀ p : ENNReal, p ≠ 0 → p ≠ ⊤ →
      eLpNorm X p μ =
        (∫⁻ ω, ‖X ω‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ∧
      eLpNorm X (⊤ : ENNReal) μ = eLpNormEssSup X μ := by
  constructor
  · intro p hp0 hpTop
    exact lp_norm_finite_spec μ X p hp0 hpTop hX
  · exact lp_norm_infty_spec μ X hX

end NumStability.HDP.Contract
