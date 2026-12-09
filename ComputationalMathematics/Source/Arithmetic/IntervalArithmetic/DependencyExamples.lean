/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.Arithmetic.IntervalArithmetic.ExactOperations
import Mathlib.Tactic

namespace NumStability

/-! # Interval endpoints for repeated operands

These formulas explain the dependency effect in for variable
endpoints.
-/

namespace RealInterval

/-- Subtracting an interval from itself yields a symmetric hull with radius
equal to the width of the original interval. -/
theorem sub_self_endpoints (x : RealInterval) :
    (x.sub x).lower = -x.width ∧ (x.sub x).upper = x.width := by
  constructor
  · change x.lower - x.upper = -(x.upper - x.lower)
    ring
  · rfl

/-- Dividing a positive interval by itself gives reciprocal ratios at the two
endpoints. -/
theorem div_self_endpoints_of_pos (x : RealInterval) (hpos : 0 < x.lower)
    (hzero : ¬ x.Contains 0) :
    (x.div x hzero).lower = x.lower / x.upper ∧
      (x.div x hzero).upper = x.upper / x.lower := by
  have hup : 0 < x.upper := hpos.trans_le x.ordered
  have hrec : 1 / x.upper ≤ 1 / x.lower := one_div_le_one_div_of_le hpos x.ordered
  have hlo : x.lower * (1 / x.upper) ≤ x.lower * (1 / x.lower) :=
    mul_le_mul_of_nonneg_left hrec hpos.le
  have hhi : x.upper * (1 / x.upper) ≤ x.upper * (1 / x.lower) :=
    mul_le_mul_of_nonneg_left hrec hup.le
  have hcrossLo : x.lower * (1 / x.upper) ≤ x.upper * (1 / x.upper) :=
    mul_le_mul_of_nonneg_right x.ordered (one_div_pos.mpr hup).le
  have hcrossHi : x.lower * (1 / x.lower) ≤ x.upper * (1 / x.lower) :=
    mul_le_mul_of_nonneg_right x.ordered (one_div_pos.mpr hpos).le
  rw [div_eq_mul_one_div x.lower x.upper, div_eq_mul_one_div x.upper x.lower]
  simp only [div, reciprocal, mul, min_eq_left hrec, max_eq_right hrec,
    min_eq_left hlo, min_eq_left hhi, min_eq_left hcrossLo,
    max_eq_right hlo, max_eq_right hhi, max_eq_right hcrossHi, true_and]

end RealInterval

end NumStability
