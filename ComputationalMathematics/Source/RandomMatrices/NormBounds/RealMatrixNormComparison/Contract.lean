import ComputationalMathematics.Analysis.OperatorNorms.RealComplexification

/-!
# Real Matrix Norm Comparison specification

Thin source contracts for the sharp rank-sensitive comparison between the
operator and Frobenius norms of a real rectangular matrix.
-/

namespace NumStability.HDP.Contract

/-- for a real rectangular matrix,
the operator norm is bounded by the Frobenius norm, which is at most
`sqrt(rank A)` times the operator norm. -/
theorem real_matrix_norm_comparison_inequalities {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    NumStability.realMatrixOperatorNorm A ≤ NumStability.frobNormRect A ∧
      NumStability.frobNormRect A ≤
        Real.sqrt (NumStability.realRectMatrixRank A : ℝ) *
          NumStability.realMatrixOperatorNorm A :=
  ⟨NumStability.realMatrixOperatorNorm_le_frobNormRect A,
    NumStability.frobNormRect_le_sqrt_rank_mul_realMatrixOperatorNorm A⟩

/-- the assertion immediately before that the displayed
relation is best possible, represented as optimality of its two coefficients. -/
theorem real_matrix_norm_comparison_best_possible :
    NumStability.RealOperatorFrobeniusRelationIsBestPossible :=
  NumStability.realOperatorFrobeniusRelation_isBestPossible

/-- Full source contract for, combining
the real-matrix inequalities with the accompanying best-possible assertion. -/
theorem real_matrix_norm_comparison {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (NumStability.realMatrixOperatorNorm A ≤ NumStability.frobNormRect A ∧
      NumStability.frobNormRect A ≤
        Real.sqrt (NumStability.realRectMatrixRank A : ℝ) *
          NumStability.realMatrixOperatorNorm A) ∧
      NumStability.RealOperatorFrobeniusRelationIsBestPossible :=
  ⟨real_matrix_norm_comparison_inequalities A,
    real_matrix_norm_comparison_best_possible⟩

end NumStability.HDP.Contract
