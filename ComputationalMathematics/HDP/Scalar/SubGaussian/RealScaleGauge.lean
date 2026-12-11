import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic

/-!
# Positive real scales for the ψ₂ gauge

The extended-real admissible scales are exactly the images of positive real
square-point witnesses. Consequently the ψ₂ norm can be written as an infimum
over those real witnesses, including when the admissible set is empty.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NumStability.HDP.Scalar.SubGaussian

/-- The admissible extended-real scales are precisely the images of real
square-point witnesses; their predicate already requires strict positivity. -/
theorem psiTwoAdmissible_set_eq_ofReal_squarePoint
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    {t : ℝ≥0∞ | PsiTwoAdmissible μ X t} =
      ENNReal.ofReal '' {K : ℝ | SubGaussianSquarePoint μ X K} := by
  ext t
  constructor
  · rintro ⟨hMeas, ht0, htTop, hInt, hBound⟩
    refine ⟨t.toReal, ?_, ENNReal.ofReal_toReal htTop⟩
    exact ⟨hMeas, ENNReal.toReal_pos ht0 htTop, hInt, hBound⟩
  · rintro ⟨K, hPoint, rfl⟩
    refine ⟨hPoint.1, (ENNReal.ofReal_ne_zero_iff).2 hPoint.2.1,
      ENNReal.ofReal_ne_top, ?_, ?_⟩
    · simpa [ENNReal.toReal_ofReal hPoint.2.1.le] using hPoint.2.2.1
    · simpa [ENNReal.toReal_ofReal hPoint.2.1.le] using hPoint.2.2.2

/-- Express the extended ψ₂ norm using positive real square-point scales.
The infimum remains in `ℝ≥0∞`, so an empty witness set has value `∞`. -/
theorem psiTwoNorm_eq_sInf_ofReal_squarePoint
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    PsiTwoNorm μ X =
      sInf (ENNReal.ofReal '' {K : ℝ | SubGaussianSquarePoint μ X K}) := by
  change sInf {t : ℝ≥0∞ | PsiTwoAdmissible μ X t} = _
  rw [psiTwoAdmissible_set_eq_ofReal_squarePoint]

end NumStability.HDP.Scalar.SubGaussian
