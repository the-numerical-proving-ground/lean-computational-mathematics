import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic
import ComputationalMathematics.Analysis.FloatingPointArithmetic.Format
import ComputationalMathematics.Analysis.FloatingPointArithmetic.NearestRoundingError
import ComputationalMathematics.Analysis.Nonassociativity
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.Error.RoundingProducts.Core
import ComputationalMathematics.Source.RoundingError.Accumulation.Accumulation.Basic

/-!
# Floating-point accuracy tests

The exact unit-roundoff probe, general exponential sensitivity and sine
approximation, and a finite-format representability lemma.
-/

noncomputable section

namespace NumStability

/-- The exact real expression behind 's unit-roundoff probe. In exact
arithmetic it is zero; nonzero values are a finite-arithmetic artifact. -/
def unitRoundoffProbeExact : ℝ :=
  |(3 : ℝ) * ((4 : ℝ) / 3 - 1) - 1|

theorem unitRoundoffProbeExact_eq_zero :
    unitRoundoffProbeExact = 0 := by
  norm_num [unitRoundoffProbeExact]
  rfl

/-- The first five odd terms of the alternating Taylor polynomial for sine:
`x - x^3/3! + x^5/5! - x^7/7! + x^9/9!`. -/
def sineTaylorOdd5 (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 5,
    (-1 : ℝ) ^ i * (x ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ))

theorem sineTaylorOdd5_eq (x : ℝ) :
    sineTaylorOdd5 x =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  norm_num [sineTaylorOdd5, Finset.sum_range_succ]
  ring_nf
  ac_rfl

/-- The exponential sensitivity identity expresses how
an absolute error `deltaW` in `w` produces relative error
`exp(deltaW) - 1` in `exp w`. -/
theorem exp_absolute_error_relative_error_eq (w deltaW : ℝ) :
    (Real.exp (w + deltaW) - Real.exp w) / Real.exp w =
      Real.exp deltaW - 1 := by
  have hw : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
  rw [Real.exp_add]
  field_simp [hw]

/-- For a nonzero small absolute error in `w`, the relative error induced in `exp w` is below
`1.01` times that absolute error. -/
theorem exp_absolute_error_relative_error_abs_lt_101_mul_abs (w deltaW : ℝ)
    (hdelta : deltaW ≠ 0) (hsmall : |deltaW| < 1 / 100) :
    |(Real.exp (w + deltaW) - Real.exp w) / Real.exp w| <
      (101 / 100 : ℝ) * |deltaW| := by
  rw [exp_absolute_error_relative_error_eq]
  exact lt_of_le_of_lt
    (real_abs_exp_sub_one_le_exp_abs_sub_one deltaW)
    (real_exp_sub_one_lt_101_mul_of_pos_of_lt_cent
      (abs_pos.mpr hdelta) hsmall)

namespace FloatingPointFormat

theorem decimalOneDigitThreeExponentFormat_normalizedExponentRepresentation_nine_tenths :
    decimalOneDigitThreeExponentFormat.normalizedExponentRepresentation
      (9 / 10 : ℝ) 0 := by
  refine ⟨false, 9, ?_, ?_, ?_⟩
  · norm_num [decimalOneDigitThreeExponentFormat, normalizedMantissa,
      mantissaInRange, minNormalMantissa]
  · norm_num [decimalOneDigitThreeExponentFormat, exponentInRange]
  · norm_num [decimalOneDigitThreeExponentFormat, normalizedValue, signValue, betaR]

theorem decimalOneDigitThreeExponentFormat_finiteSystem_nine_tenths :
    decimalOneDigitThreeExponentFormat.finiteSystem (9 / 10 : ℝ) :=
  Or.inr (Or.inl
    (decimalOneDigitThreeExponentFormat.normalizedExponentRepresentation_normalizedSystem
      decimalOneDigitThreeExponentFormat_normalizedExponentRepresentation_nine_tenths))

end FloatingPointFormat
end NumStability

end
