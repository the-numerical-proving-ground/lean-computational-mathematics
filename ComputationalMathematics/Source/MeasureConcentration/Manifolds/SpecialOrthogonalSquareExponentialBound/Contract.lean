import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalSquareExponentialBound.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalPsiTwoConcentration.Contract
import ComputationalMathematics.HDP.Scalar.SubGaussian.SquareExponential

/-!
# Concentration on `SO(n)` in square-exponential form: proof

For a measurable centered variable `Z` and a scale `b ≥ 0`, the bound `‖Z‖_{ψ₂} ≤ b` is
equivalent to `Z = 0` almost surely when `b = 0`, and to integrability of `exp (Z² / b²)`
with `E exp (Z² / b²) ≤ 2` when `b > 0` (`psiTwoNorm_le_ofReal_iff_squareExponential`).
Applied at the scale `b = C · sInf (nonnegativeAdmissible f) / √n`, this makes the statement
equivalent, with the same constant `C`, to the centered `ψ₂` form
`SpecialOrthogonalPsiTwoConcentration.Statement`, which is proved.
-/

noncomputable section

universe u

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumStability.HDP.Contract.SpecialOrthogonalSquareExponentialBound

open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- The Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MetricSpace (SpecialOrthogonal n) := frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

theorem statement_equivalence :
    Statement.{u} ↔ SpecialOrthogonalPsiTwoConcentration.Statement.{u} := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro n hn Ω _ P _ X hX hLaw f hf
    obtain ⟨hInt, hZ, hM⟩ := h n hn Ω P X hX hLaw f hf
    have hb : 0 ≤ C * sInf (nonnegativeAdmissible f) / Real.sqrt n :=
      div_nonneg (mul_nonneg hC.le (sInf_nonnegativeAdmissible_nonneg f hf)) (Real.sqrt_nonneg _)
    have hnorm := (psiTwoNorm_le_ofReal_iff_squareExponential P _ hZ _ hb).mpr hM
    exact ⟨hInt, isSubGaussian_iff_psiTwoNorm_finite.mpr (hnorm.trans_lt ENNReal.ofReal_lt_top), hnorm⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro n hn Ω _ P _ X hX hLaw f hf
    obtain ⟨hInt, hSub, hnorm⟩ := h n hn Ω P X hX hLaw f hf
    have hb : 0 ≤ C * sInf (nonnegativeAdmissible f) / Real.sqrt n :=
      div_nonneg (mul_nonneg hC.le (sInf_nonnegativeAdmissible_nonneg f hf)) (Real.sqrt_nonneg _)
    exact ⟨hInt, hSub.1, (psiTwoNorm_le_ofReal_iff_squareExponential P _ hSub.1 _ hb).mp hnorm⟩

theorem contract : Statement.{u} :=
  statement_equivalence.mpr SpecialOrthogonalPsiTwoConcentration.contract


end NumStability.HDP.Contract.SpecialOrthogonalSquareExponentialBound
