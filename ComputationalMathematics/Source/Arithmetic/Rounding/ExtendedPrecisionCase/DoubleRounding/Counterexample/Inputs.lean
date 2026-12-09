import ComputationalMathematics.Analysis.FloatingPointArithmetic.Format
import ComputationalMathematics.Analysis.FloatingPointArithmetic.IeeeSpecialValueOperations.Results

/-!
# Double-rounding inputs

The local extended format and exact source value used by the
double-rounding results.
-/

namespace NumStability

noncomputable section

namespace FloatingPointFormat

/-! ## `sqrt (1 - 2^-53)`-/

/-- A local binary extended format with a 64-bit mantissa. The exponent range
is restricted to the neighborhood of `1`, which is the only range used by
's `sqrt (1 - 2^-53)` example. -/
def binary64MantissaExtendedLocalFormat : FloatingPointFormat where
  beta := 2
  t := 64
  emin := 0
  emax := 1
  beta_ge_two := by norm_num
  t_pos := by norm_num
  emin_le_emax := by norm_num

/-- The exact real value in. -/
noncomputable def doubleRoundingSource : ℝ :=
  Real.sqrt (1 - (2 : ℝ) ^ (-53 : ℤ))

end FloatingPointFormat

end

end NumStability
