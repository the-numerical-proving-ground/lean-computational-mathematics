import ComputationalMathematics.HDP.Scalar.Preliminaries.Basic

/-!
Lp Space specification interface.

This leaf states the source's finite-norm membership criterion for measurable
representatives.  The reusable producer also owns the standard
almost-everywhere quotient, but the audited theorem does not attribute that
unstated quotient convention to the printed set-builder.
-/

namespace NumStability.HDP.Contract

open MeasureTheory

/-- For a measurable representative and a positive exponent, membership in
`L^p` is exactly finiteness of the extended `L^p` norm. -/
theorem lp_space_spec
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ENNReal) (_hp : p ≠ 0)
    (X : Ω → ℝ) (_hX : AEStronglyMeasurable X μ) :
    (NumStability.HDP.Scalar.Preliminaries.lpNormSpaceModel μ p).representativeMember X ↔
      eLpNorm X p μ < ⊤ :=
  memLp_iff

end NumStability.HDP.Contract
