/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import ComputationalMathematics.Analysis.LeadingDigits.Decimal
import ComputationalMathematics.Analysis.LeadingDigits.Empirical
import ComputationalMathematics.Analysis.LeadingDigits.LogarithmicDistribution

namespace NumStability

noncomputable section

/-!
# Samples for empirical leading-digit distributions

Generate powers or factorials over an arbitrary finite index range.
The empirical-frequency and logarithmic-distribution imports supply the
comparison tools for these and other numerical samples.
-/

/-- Consecutive powers of a natural-number base, starting at `start`. -/
def naturalPowerSample {sampleSize : ℕ} (base start : ℕ) : Fin sampleSize → ℝ :=
  fun i => (base ^ (start + i.val) : ℕ)

theorem naturalPowerSample_pos {sampleSize base : ℕ} (hbase : 0 < base)
    (start : ℕ) (i : Fin sampleSize) :
    0 < naturalPowerSample base start i := by
  unfold naturalPowerSample
  exact_mod_cast (Nat.pow_pos (n := start + i.val) hbase)

/-- Consecutive factorials, starting at `start`. -/
def naturalFactorialSample {sampleSize : ℕ} (start : ℕ) : Fin sampleSize → ℝ :=
  fun i => (Nat.factorial (start + i.val) : ℕ)

theorem naturalFactorialSample_pos {sampleSize : ℕ} (start : ℕ) (i : Fin sampleSize) :
    0 < naturalFactorialSample start i := by
  unfold naturalFactorialSample
  exact_mod_cast (Nat.factorial_pos (start + i.val))

end

end NumStability
