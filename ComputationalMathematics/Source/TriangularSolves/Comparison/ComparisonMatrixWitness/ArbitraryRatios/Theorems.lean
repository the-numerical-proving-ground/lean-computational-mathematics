-- ComputationalMathematics/Source/TriangularSolves/Comparison/ComparisonMatrixWitness/ArbitraryRatios/Theorems.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Split component of a mixed/multi-destination owner.
-- Historical owner: the related development. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basis
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Interval.Finset.Fin
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LinearSystems.Triangular
import ComputationalMathematics.Algorithms.MMatrix
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.ArbitraryOrder
import ComputationalMathematics.Source.TriangularSolves.Accumulation.ResidualBounds.GlobalEnvelopeCounterexample.All
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ConditionNumbers
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ForwardErrorKernels
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.MonomialAndSVDScaling
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ExactComponentwiseSensitivity
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.SharpForwardError
import ComputationalMathematics.Source.TriangularSolves.Accumulation.ExecutorBounds.FanInExecutor.Executor
import ComputationalMathematics.Source.TriangularSolves.Comparison.RowDominance.CorrectedCondition.RowDominance
import ComputationalMathematics.Source.TriangularSolves.Comparison.RowDominance.Entrywise.Basic
import ComputationalMathematics.Source.TriangularSolves.FiniteArithmetic.NoGuardSubstitution.Aliases
import ComputationalMathematics.Source.TriangularSolves.Comparison.ComparisonMatrixWitness.RatioWitness
import ComputationalMathematics.Source.TriangularSolves.FiniteArithmetic.UnitTriangularSubstitution.Bound
import ComputationalMathematics.Source.TriangularSolves.Comparison.MMatrixSubstitution.Comparison
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.InverseNormBounds.ZInverse
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.ComparisonInverseBounds.VectorBounds
import ComputationalMathematics.Source.TriangularSolves.Comparison.DiagonalScaling.Bounds
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.SingleEntrySingularity.RankOne
import ComputationalMathematics.Source.TriangularSolves.Conditioning.KahanSingularValues.KahanMatrix
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.BackwardErrorAnalysis.Core
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.ComparisonBounds
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.ComparisonBoundsPrelude
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.NormBounds
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsLower
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsPrelude
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsUpper
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.AllOrdersEnvelope
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.Factors
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.ResidualForwardBounds

/-!
# Theorems

Relocated from the related development by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


--
--
-- entry points for, "Triangular Systems".
-- The detailed proofs remain in the focused triangular-system modules; this
-- file provides stable analysis labels and light wrappers around those results.















namespace NumStability

open scoped BigOperators

/-! ## Backward Error Analysis -/

















































































































/-! ## Forward Error Analysis -/













































































private theorem ratioWitnessInv_row0_abs_sum (lam : ℝ) (hlam : 0 ≤ lam) :
    ∑ j : Fin 3, |ratioWitnessInv lam 0 j| = lam + lam ^ 2 := by
  simp [Fin.sum_univ_three, ratioWitnessInv, abs_of_nonneg hlam,
    abs_of_nonneg (sq_nonneg lam)]


private theorem ratioWitnessComparisonInv_row0_abs_sum (lam : ℝ)
    (hlam : 0 ≤ lam) :
    ∑ j : Fin 3, |ratioWitnessComparisonInv lam 0 j| =
      lam + lam ^ 2 + 2 * lam ^ 3 := by
  have hcube : 0 ≤ lam ^ 3 := by
    calc
      0 ≤ lam * lam ^ 2 := mul_nonneg hlam (sq_nonneg lam)
      _ = lam ^ 3 := by ring
  simp [Fin.sum_univ_three, ratioWitnessComparisonInv,
    abs_of_nonneg hlam, abs_of_nonneg (sq_nonneg lam), abs_of_nonneg hcube]


private theorem ratioWitnessComparisonInv_col2_abs_sum (lam : ℝ)
    (hlam : 0 ≤ lam) :
    ∑ i : Fin 3, |ratioWitnessComparisonInv lam i 2| =
      2 * lam ^ 3 + 2 * lam ^ 2 := by
  have hcube : 0 ≤ lam ^ 3 := by
    calc
      0 ≤ lam * lam ^ 2 := mul_nonneg hlam (sq_nonneg lam)
      _ = lam ^ 3 := by ring
  simp [Fin.sum_univ_three, ratioWitnessComparisonInv,
    abs_of_nonneg (sq_nonneg lam), abs_of_nonneg hcube]
  ring


private theorem ratioWitnessInv_infNorm_le (lam : ℝ) (hlam : 1 ≤ lam) :
    infNorm (ratioWitnessInv lam) ≤ 2 * lam ^ 2 := by
  have hlam0 : 0 ≤ lam := by linarith
  apply infNorm_le_of_row_sum_le
  · intro i
    fin_cases i
    · simp [Fin.sum_univ_three, ratioWitnessInv, abs_of_nonneg hlam0,
        abs_of_nonneg (sq_nonneg lam)]
      nlinarith
    · simp [Fin.sum_univ_three, ratioWitnessInv,
        abs_of_nonneg hlam0, abs_of_nonneg (sq_nonneg lam)]
      nlinarith
    · simp [Fin.sum_univ_three, ratioWitnessInv,
        abs_of_nonneg (sq_nonneg lam)]
      nlinarith
  · nlinarith


private theorem ratioWitnessInv_oneNorm_le (lam : ℝ) (hlam : 1 ≤ lam) :
    oneNorm (ratioWitnessInv lam) ≤ 2 * lam ^ 2 := by
  have hlam0 : 0 ≤ lam := by linarith
  apply oneNorm_le_of_col_sum_le
  · intro j
    fin_cases j
    · simp [Fin.sum_univ_three, ratioWitnessInv, abs_of_nonneg hlam0]
      nlinarith
    · simp [Fin.sum_univ_three, ratioWitnessInv,
        abs_of_nonneg hlam0, abs_of_nonneg (sq_nonneg lam)]
      nlinarith
    · simp [Fin.sum_univ_three, ratioWitnessInv,
        abs_of_nonneg (sq_nonneg lam)]
      nlinarith
  · nlinarith


/-- appendix witness in the infinity norm:
for `λ ≥ 1`, the ratio `‖M(T(λ))⁻¹‖∞ / ‖T(λ)⁻¹‖∞` is at least `λ`. -/
theorem comparisonInverseInfNormRatio_ge_lambda (lam : ℝ) (hlam : 1 ≤ lam) :
    lam ≤
      infNorm (ratioWitnessComparisonInv lam) /
        infNorm (ratioWitnessInv lam) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hlamne : lam ≠ 0 := by linarith
  have hnum_row :=
    row_sum_le_infNorm (ratioWitnessComparisonInv lam) (0 : Fin 3)
  rw [ratioWitnessComparisonInv_row0_abs_sum lam hlam0] at hnum_row
  have hnum : 2 * lam ^ 3 ≤ infNorm (ratioWitnessComparisonInv lam) := by
    nlinarith
  have hden := ratioWitnessInv_infNorm_le lam hlam
  have hden_row := row_sum_le_infNorm (ratioWitnessInv lam) (0 : Fin 3)
  rw [ratioWitnessInv_row0_abs_sum lam hlam0] at hden_row
  have hden_pos : 0 < infNorm (ratioWitnessInv lam) := by
    nlinarith
  have hscale_pos : 0 < 2 * lam ^ 2 := by nlinarith
  have hmid :
      infNorm (ratioWitnessComparisonInv lam) / (2 * lam ^ 2) ≤
        infNorm (ratioWitnessComparisonInv lam) /
          infNorm (ratioWitnessInv lam) := by
    field_simp [hscale_pos.ne', hden_pos.ne']
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hden
        (infNorm_nonneg (ratioWitnessComparisonInv lam)))
  calc
    lam = (2 * lam ^ 3) / (2 * lam ^ 2) := by
          field_simp [hlamne]
    _ ≤ infNorm (ratioWitnessComparisonInv lam) / (2 * lam ^ 2) :=
          div_le_div_of_nonneg_right hnum hscale_pos.le
    _ ≤ infNorm (ratioWitnessComparisonInv lam) /
          infNorm (ratioWitnessInv lam) := hmid


/-- appendix witness in the one norm:
for `λ ≥ 1`, the ratio `‖M(T(λ))⁻¹‖₁ / ‖T(λ)⁻¹‖₁` is at least `λ`. -/
theorem comparisonInverseOneNormRatio_ge_lambda (lam : ℝ) (hlam : 1 ≤ lam) :
    lam ≤
      oneNorm (ratioWitnessComparisonInv lam) /
        oneNorm (ratioWitnessInv lam) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hlamne : lam ≠ 0 := by linarith
  have hnum_col :=
    col_sum_le_oneNorm (ratioWitnessComparisonInv lam) (2 : Fin 3)
  rw [ratioWitnessComparisonInv_col2_abs_sum lam hlam0] at hnum_col
  have hnum : 2 * lam ^ 3 ≤ oneNorm (ratioWitnessComparisonInv lam) := by
    nlinarith
  have hden := ratioWitnessInv_oneNorm_le lam hlam
  have hden_col :=
    col_sum_le_oneNorm (ratioWitnessInv lam) (2 : Fin 3)
  simp [Fin.sum_univ_three, ratioWitnessInv, abs_of_nonneg (sq_nonneg lam)]
    at hden_col
  have hden_pos : 0 < oneNorm (ratioWitnessInv lam) := by
    nlinarith
  have hscale_pos : 0 < 2 * lam ^ 2 := by nlinarith
  have hmid :
      oneNorm (ratioWitnessComparisonInv lam) / (2 * lam ^ 2) ≤
        oneNorm (ratioWitnessComparisonInv lam) /
          oneNorm (ratioWitnessInv lam) := by
    field_simp [hscale_pos.ne', hden_pos.ne']
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hden
        (oneNorm_nonneg (ratioWitnessComparisonInv lam)))
  calc
    lam = (2 * lam ^ 3) / (2 * lam ^ 2) := by
          field_simp [hlamne]
    _ ≤ oneNorm (ratioWitnessComparisonInv lam) / (2 * lam ^ 2) :=
          div_le_div_of_nonneg_right hnum hscale_pos.le
    _ ≤ oneNorm (ratioWitnessComparisonInv lam) /
          oneNorm (ratioWitnessInv lam) := hmid


/-- the witness makes both the `1`- and `∞`-norm
comparison-inverse ratios arbitrarily large. -/
theorem comparisonInverseRatios_arbitrarily_large (R : ℝ) :
    ∃ lam : ℝ, 1 ≤ lam ∧
      R ≤ infNorm (ratioWitnessComparisonInv lam) /
            infNorm (ratioWitnessInv lam) ∧
      R ≤ oneNorm (ratioWitnessComparisonInv lam) /
            oneNorm (ratioWitnessInv lam) := by
  refine ⟨max 1 R, le_max_left _ _, ?_, ?_⟩
  · exact le_trans (le_max_right _ _) <|
      comparisonInverseInfNormRatio_ge_lambda (max 1 R) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) <|
      comparisonInverseOneNormRatio_ge_lambda (max 1 R) (le_max_left _ _)

end NumStability
