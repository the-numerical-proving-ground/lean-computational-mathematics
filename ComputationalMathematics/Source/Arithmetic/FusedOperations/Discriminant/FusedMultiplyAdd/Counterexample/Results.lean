-- ComputationalMathematics/Source/Arithmetic/FusedOperations/Discriminant/FusedMultiplyAdd/Counterexample/Results.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Whole-owner block relocation.
-- Historical owner: the related development. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import ComputationalMathematics.Source.Arithmetic.FusedOperations.Discriminant.FusedMultiplyAdd.Basic

/-!
# Results

Relocated from the related development by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


/-!
# Counterexample

Historical path, retained so existing imports of the related development
keep resolving. Most of its declarations moved unchanged to the
canonical modules imported above.

The declarations still defined below are private declarations and
their users. Lean mangles a private name to
`_private.<module>.<n>.<name>`, so relocating one renames it and
breaks the frozen declaration graph; anything referring to one must
therefore stay with it. This module is a declaration-bearing facade,
not a pure import shim.
-/

noncomputable section

namespace NumStability

private theorem FmaDiscriminantInput_normalizedSystem :
    FloatingPointFormat.ieeeSingleFormat.normalizedSystem
      FmaDiscriminantInput := by
  refine ⟨false, 8388609, (1 : ℤ), ?_, ?_, rfl⟩
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa,
      FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]

private theorem FmaDiscriminantRoundedSquare_normalizedSystem :
    FloatingPointFormat.ieeeSingleFormat.normalizedSystem
      FmaDiscriminantRoundedSquare := by
  refine ⟨false, 8388610, (1 : ℤ), ?_, ?_, rfl⟩
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa,
      FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]

private theorem FmaDiscriminantSquareNext_normalizedSystem :
    FloatingPointFormat.ieeeSingleFormat.normalizedSystem
      FmaDiscriminantSquareNext := by
  refine ⟨false, 8388611, (1 : ℤ), ?_, ?_, rfl⟩
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa,
      FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]

private theorem FmaDiscriminantSquare_strict_between :
    FmaDiscriminantRoundedSquare <
        FmaDiscriminantInput * FmaDiscriminantInput ∧
      FmaDiscriminantInput * FmaDiscriminantInput <
        FmaDiscriminantSquareNext := by
  rw [FmaDiscriminantInput_value,
    FmaDiscriminantRoundedSquare_value,
    FmaDiscriminantSquareNext_value]
  norm_num [zpow_neg]

private theorem FmaDiscriminantSquare_left_closer :
    |FmaDiscriminantInput * FmaDiscriminantInput -
        FmaDiscriminantRoundedSquare| <
      |FmaDiscriminantInput * FmaDiscriminantInput -
        FmaDiscriminantSquareNext| := by
  rw [FmaDiscriminantInput_value,
    FmaDiscriminantRoundedSquare_value,
    FmaDiscriminantSquareNext_value]
  norm_num [zpow_neg, abs_of_nonneg, abs_of_neg]

private theorem FmaDiscriminantSquare_finiteNormalRange :
    FloatingPointFormat.ieeeSingleFormat.finiteNormalRange
      (FmaDiscriminantInput * FmaDiscriminantInput) := by
  let fmt := FloatingPointFormat.ieeeSingleFormat
  have hlo :=
    fmt.normalizedSystem_finiteNormalRange
      FmaDiscriminantRoundedSquare_normalizedSystem
  have hhi :=
    fmt.normalizedSystem_finiteNormalRange
      FmaDiscriminantSquareNext_normalizedSystem
  have hrounded_pos : 0 < FmaDiscriminantRoundedSquare := by
    rw [FmaDiscriminantRoundedSquare_value]
    positivity
  have hnext_pos : 0 < FmaDiscriminantSquareNext := by
    rw [FmaDiscriminantSquareNext_value]
    positivity
  have hproduct_pos :
      0 < FmaDiscriminantInput * FmaDiscriminantInput := by
    rw [FmaDiscriminantInput_value]
    positivity
  rw [FloatingPointFormat.finiteNormalRange, abs_of_pos hproduct_pos]
  rw [FloatingPointFormat.finiteNormalRange,
    abs_of_pos hrounded_pos] at hlo
  rw [FloatingPointFormat.finiteNormalRange,
    abs_of_pos hnext_pos] at hhi
  exact ⟨hlo.1.trans FmaDiscriminantSquare_strict_between.1.le,
    FmaDiscriminantSquare_strict_between.2.le.trans hhi.2⟩

/-- The first binary32 product rounds downward to `1 + 2^-22`. -/
theorem FmaDiscriminantInput_square_rounds_down :
    FloatingPointFormat.ieeeSingleFormat.finiteRoundToEvenOp BasicOp.mul
        FmaDiscriminantInput FmaDiscriminantInput =
      FmaDiscriminantRoundedSquare := by
  let fmt := FloatingPointFormat.ieeeSingleFormat
  let a := FmaDiscriminantRoundedSquare
  let b := FmaDiscriminantSquareNext
  let x := FmaDiscriminantInput * FmaDiscriminantInput
  have hm : fmt.normalizedMantissa 8388610 := by
    norm_num [fmt, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa,
      FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  have hmnext : fmt.normalizedMantissa (8388610 + 1) := by
    norm_num [fmt, FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa,
      FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  have hadj : fmt.realOrderAdjacentNormalized a b :=
    fmt.realOrderAdjacentNormalized_of_sameExponentAdjacentNormalized
      ⟨false, 8388610, (1 : ℤ), hm, hmnext, Or.inl ⟨rfl, rfl⟩⟩
  have hpolicy : fmt.sourceRoundToEvenEvidence x (fmt.finiteRoundToEven x) :=
    fmt.finiteRoundToEven_sourceRoundToEvenEvidence_of_finiteNormalRange
      FmaDiscriminantSquare_finiteNormalRange
  have hround : fmt.finiteRoundToEven x = a :=
    fmt.sourceRoundToEvenEvidence_eq_left_of_realOrderAdjacent_strict_between_left_closer
      hpolicy hadj FmaDiscriminantSquare_strict_between
        FmaDiscriminantSquare_left_closer
  simpa [FloatingPointFormat.finiteRoundToEvenOp, BasicOp.exact,
    fmt, x, a] using hround

private theorem FmaDiscriminantCorrection_finiteSystem :
    FloatingPointFormat.ieeeSingleFormat.finiteSystem
      (fusedMultiplyAddExact (-FmaDiscriminantInput)
        FmaDiscriminantInput FmaDiscriminantRoundedSquare) := by
  have hexact :
      fusedMultiplyAddExact (-FmaDiscriminantInput)
          FmaDiscriminantInput FmaDiscriminantRoundedSquare =
        -(2 : ℝ) ^ (-46 : ℤ) := by
    rw [FmaDiscriminantInput_value,
      FmaDiscriminantRoundedSquare_value]
    norm_num [fusedMultiplyAddExact, zpow_neg]
  rw [hexact]
  refine Or.inr (Or.inl ⟨true, 8388608, (-45 : ℤ), ?_, ?_, ?_⟩)
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedMantissa,
      FloatingPointFormat.mantissaInRange,
      FloatingPointFormat.minNormalMantissa]
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.exponentInRange]
  · norm_num [FloatingPointFormat.ieeeSingleFormat,
      FloatingPointFormat.normalizedValue,
      FloatingPointFormat.signValue,
      FloatingPointFormat.betaR, zpow_neg]

private theorem FmaDiscriminantFma_value :
    FloatingPointFormat.ieeeSingleFormat.finiteRoundToEvenFMA
        (-FmaDiscriminantInput) FmaDiscriminantInput
        FmaDiscriminantRoundedSquare =
      -(2 : ℝ) ^ (-46 : ℤ) := by
  rw [FloatingPointFormat.finiteRoundToEvenFMA_eq_exact_of_finiteSystem
    FmaDiscriminantCorrection_finiteSystem]
  rw [FmaDiscriminantInput_value,
    FmaDiscriminantRoundedSquare_value]
  norm_num [fusedMultiplyAddExact, zpow_neg]

/-- Concrete closure of 's discriminant warning.

With `a = b = c = 1 + 2^-23`, the exact discriminant `b^2-a*c` is zero.
The separately rounded product is `1 + 2^-22`, but using one FMA for
`fl(b^2)-a*c` returns exactly `-2^-46`, hence a negative radicand.
-/
theorem fma_discriminant_source_counterexample_ieeeSingle :
    let fmt := FloatingPointFormat.ieeeSingleFormat
    let b := FmaDiscriminantInput
    fmt.finiteSystem b ∧
      b * b - b * b = 0 ∧
      fmt.finiteRoundToEvenOp BasicOp.mul b b =
        FmaDiscriminantRoundedSquare ∧
      fmt.finiteRoundToEvenFMA (-b) b
          (fmt.finiteRoundToEvenOp BasicOp.mul b b) =
        -(2 : ℝ) ^ (-46 : ℤ) ∧
      fmt.finiteRoundToEvenFMA (-b) b
          (fmt.finiteRoundToEvenOp BasicOp.mul b b) < 0 := by
  dsimp
  have hfinite :
      FloatingPointFormat.ieeeSingleFormat.finiteSystem
        FmaDiscriminantInput :=
    Or.inr (Or.inl FmaDiscriminantInput_normalizedSystem)
  rw [FmaDiscriminantInput_square_rounds_down]
  exact ⟨hfinite, by ring, rfl, FmaDiscriminantFma_value, by
    simpa only [FmaDiscriminantFma_value] using
      (neg_lt_zero.mpr (by positivity : 0 < (2 : ℝ) ^ (-46 : ℤ)))⟩

end NumStability

end
