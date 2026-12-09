
import ComputationalMathematics.FloatingPoint.FusedMultiplyAdd.Core

/-!
# Discriminant FusedMultiplyAdd Basic

Canonical destination for material split out of
the related development by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

noncomputable section

namespace NumStability

/-- The binary32 input `1 + 2^-23`. -/
def FmaDiscriminantInput : ℝ :=
  FloatingPointFormat.ieeeSingleFormat.normalizedValue false 8388609 (1 : ℤ)

/-- The binary32 value `1 + 2^-22`, immediately below the exact input square. -/
def FmaDiscriminantRoundedSquare : ℝ :=
  FloatingPointFormat.ieeeSingleFormat.normalizedValue false 8388610 (1 : ℤ)

/-- The next binary32 value above `FmaDiscriminantRoundedSquare`. -/
def FmaDiscriminantSquareNext : ℝ :=
  FloatingPointFormat.ieeeSingleFormat.normalizedValue false 8388611 (1 : ℤ)

theorem FmaDiscriminantInput_value :
    FmaDiscriminantInput =
      (8388609 : ℝ) * (2 : ℝ) ^ (-23 : ℤ) := by
  norm_num [FmaDiscriminantInput,
    FloatingPointFormat.ieeeSingleFormat,
    FloatingPointFormat.normalizedValue,
    FloatingPointFormat.signValue,
    FloatingPointFormat.betaR, zpow_neg]

theorem FmaDiscriminantRoundedSquare_value :
    FmaDiscriminantRoundedSquare =
      (8388610 : ℝ) * (2 : ℝ) ^ (-23 : ℤ) := by
  norm_num [FmaDiscriminantRoundedSquare,
    FloatingPointFormat.ieeeSingleFormat,
    FloatingPointFormat.normalizedValue,
    FloatingPointFormat.signValue,
    FloatingPointFormat.betaR, zpow_neg]

theorem FmaDiscriminantSquareNext_value :
    FmaDiscriminantSquareNext =
      (8388611 : ℝ) * (2 : ℝ) ^ (-23 : ℤ) := by
  norm_num [FmaDiscriminantSquareNext,
    FloatingPointFormat.ieeeSingleFormat,
    FloatingPointFormat.normalizedValue,
    FloatingPointFormat.signValue,
    FloatingPointFormat.betaR, zpow_neg]

end NumStability

end
