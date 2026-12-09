import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.QR.Givens.EndToEnd.Core
import ComputationalMathematics.Source.LeastSquares.Underdetermined.SolutionSet.QRFoundations
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Pseudoinverse.QRFoundations
import ComputationalMathematics.Source.LeastSquares.Underdetermined.RowwiseBackwardError.SourceClosure.SourceClosure

/-!
# Supplement

Historical W04 compatibility facade retaining the exact private reverse closure.
-/

--
-- Strict source closure for and the Q-method output.





namespace NumStability

open scoped BigOperators Matrix.Norms.Frobenius

/-!
The assumes full row rank and a condition of the form
`cond₂(A) m n γₙ < 1`; it does not assume that a computed triangular factor
has nonzero diagonal.  The older concrete endpoints exposed that operational
fact as an additional domain field.  This file derives it from the already
proved QR row perturbation and the printed small-condition hypothesis.

For the retained-trace Givens route, the same source closure also absorbs the
separate `Q_hat` replay-radius premise into one explicit schedule gamma index.
-/



















































































































































































































/--  on the actual rounded Householder output, now with exactly
the printed rank/small-condition source surface (plus model gamma validity). -/
theorem computed_qhat_rowwise_backward_stable_source
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real) (b : Fin m -> Real)
    (hm : 0 < m)
    (hfull : lsRealRectColRank (finiteTranspose A) = m)
    (hvalid : gammaValid fp (QMethodRoundedGammaIndex m k))
    (hCondSmall :
      gamma fp (QMethodRoundedGammaIndex m k) *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A) < 1) :
    let Q_hat := fl_householderQRPanel_Qhat fp (m + k) m (finiteTranspose A)
    let R_hat : Fin m -> Fin m -> Real := fun i j =>
      fl_householderQRPanel_R fp (m + k) m (finiteTranspose A)
        (Fin.castAdd k i) j
    let y1 := fl_forwardSub fp m (matTranspose R_hat) b
    let x_hat := matMulVec (m + k) Q_hat
      (Fin.append y1 (0 : Fin k -> Real))
    UndetRowwiseBackwardErrorBounded m (m + k) A b x_hat
      (gamma fp (QMethodRoundedGammaIndex m k)) := by
  exact computed_qhat_rowwise_backward_stable_gamma
    fp A b hm
      (QMethodFullRowRankComputedQRDomain.of_source_smallness
        fp A hm hfull hvalid hCondSmall)
      hvalid hCondSmall

/-! ## Retained-trace Givens replay smallness -/




















































































































































































































/-- The Givens alternative of with all operational guards
derived from source rank, one schedule gamma-validity hypothesis, and the
printed small-condition inequality. -/
theorem givens_actual_rounded_rowwise_backward_stable_source
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real) (b : Fin m -> Real)
    (hm : 0 < m)
    (hfull : lsRealRectColRank (finiteTranspose A) = m)
    (hvalid : gammaValid fp (GivensOperationalGammaIndex m k))
    (hCondSmall :
      3 * (GivensActualRoundedRowwiseCoefficient fp m k *
        Real.sqrt (((m + k : Nat) : Real)) *
        underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) < 1) :
    UndetRowwiseBackwardErrorBounded m (m + k) A b
      (GivensActualRoundedOutput fp m k A b (by
        exact GivensOperationalGammaIndex.valid8
          fp m k hm hvalid))
      (Real.sqrt 2 *
        GivensActualRoundedRowwiseCoefficient fp m k) := by
  have hvalid8 : gammaValid fp 8 :=
    GivensOperationalGammaIndex.valid8 fp m k hm hvalid
  have hvalidM : gammaValid fp m :=
    GivensOperationalGammaIndex.validM fp m k hm hvalid
  have hdiag :=
    givens_actual_topBlock_nonbreakdown_of_source_smallness
      fp A hm hfull hvalid hCondSmall
  have hgram : Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) ≠ 0 :=
    rectGram_det_ne_zero_of_transpose_full_col_rank A hfull
  have hQsmall :=
    GivensActualReplayEtaQ_lt_one_of_operational_gammaValid
      fp m k hm hvalid
  simpa using
    givens_actual_rounded_rowwise_backward_stable
      fp A b hm hvalid8 hdiag hvalidM hgram hQsmall hCondSmall

end NumStability
