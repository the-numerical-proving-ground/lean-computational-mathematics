import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.BackwardError.Rowwise.UnderdeterminedSolve
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.QR.Givens.BackwardError.Core
import ComputationalMathematics.Source.OrthogonalFactorizations.ElementaryTransformations
import ComputationalMathematics.Source.LeastSquares.Underdetermined.RowwiseBackwardError.HouseholderQMethod.UnderdeterminedSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.RowwiseBackwardError.RowwiseBackwardError

/-!
# Givens Q Method

W04 semantic leaf; declaration commands are preserved byte-for-byte from C0006.
-/

--
--  through the concrete staged Givens QR factorization of A^T.



namespace NumStability

/-- The Givens and Householder source contracts have identical
    algebraic fields.  This lossless adapter exposes a Givens certificate to
    the method-independent QR-to-Q-method handoff in `UnderdeterminedSolve`.

    The target type retains its historical Householder name, but this theorem
    uses no Householder-specific fact. -/
theorem givens_qr_backward_error_to_generic_certificate
    {rows cols : Nat}
    {A : Fin rows -> Fin cols -> Real}
    {Q : Fin rows -> Fin rows -> Real}
    {R_hat : Fin rows -> Fin cols -> Real}
    {etaQR : Real}
    (hqr : OrthogonalFactor.LauchliOrthogonality.GivensQRBackwardError
      rows cols A Q R_hat etaQR) :
    OrthogonalFactor.HouseholderQRNormwiseBackwardError.HouseholderQRBackwardError
      rows cols A Q R_hat etaQR := by
  exact
    { upper := hqr.upper
      orth := hqr.orth
      result := hqr.result }

/-- Method-independent handoff specialized to a supplied Givens
    QR certificate for `A^T`.  The top-block diagonal condition is exactly the
    nonbreakdown condition needed by the rounded triangular solve. -/
theorem q_method_rowwise_backward_stable_of_givens_qr_transpose_certificate
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real)
    (Q : Fin (m + k) -> Fin (m + k) -> Real)
    (R_tall : Fin (m + k) -> Fin m -> Real)
    (b : Fin m -> Real)
    {etaQR : Real} (hetaQR : 0 <= etaQR)
    (hqr : OrthogonalFactor.LauchliOrthogonality.GivensQRBackwardError (m + k) m
      (finiteTranspose A) Q R_tall etaQR)
    (hdiag : forall i : Fin m,
      Not (R_tall (Fin.castAdd k i) i = 0))
    (hvalidTri : gammaValid fp m)
    (hvalidTri2 : gammaValid fp (2 * m)) :
    UndetRowwiseBackwardErrorBounded m (m + k) A b
      (matMulVec (m + k) Q
        (Fin.append
          (fl_forwardSub fp m
            (matTranspose (fun i j => R_tall (Fin.castAdd k i) j)) b)
          (0 : Fin k -> Real)))
      (etaQR + gamma fp m * (1 + etaQR)) := by
  exact
    q_method_rowwise_backward_stable_of_qr_transpose_certificate
      fp A Q R_tall b hetaQR
      (givens_qr_backward_error_to_generic_certificate hqr)
      hdiag hvalidTri hvalidTri2

/-- The conservative staged Givens coefficient is nonnegative under the
    coefficient-kernel validity hypothesis used by. -/
theorem givens_qr_gamma_tilde_nonneg
    (fp : FPModel) (rows cols : Nat)
    (hvalidGivens : gammaValid fp 8) :
    0 <= OrthogonalFactor.LauchliOrthogonality.gamma_tilde fp rows cols := by
  have hbase :
      0 <= gamma fp 8 * Real.sqrt (rows : Real) :=
    mul_nonneg (gamma_nonneg fp hvalidGivens) (Real.sqrt_nonneg _)
  have hstage :
      0 <= residualAccumBound
        (gamma fp 8 * Real.sqrt (rows : Real))
        (givensQRStageTaskList rows cols
          (givensQRStageCount rows cols)).length :=
    residualAccumBound_nonneg _ hbase _
  have htotal :
      0 <= residualAccumBound
        (residualAccumBound
          (gamma fp 8 * Real.sqrt (rows : Real))
          (givensQRStageTaskList rows cols
            (givensQRStageCount rows cols)).length)
        (givensQRStageCount rows cols) :=
    residualAccumBound_nonneg _ hstage _
  simpa [OrthogonalFactor.LauchliOrthogonality.gamma_tilde] using htotal











































/-- Proved row-wise coefficient for the exact-witness Givens Q-method path:
    the staged Givens QR coefficient, the triangular-solve coefficient, and
    their product term. -/
noncomputable def GivensQMethodRowwiseCoefficient
    (fp : FPModel) (m k : Nat) : Real :=
  OrthogonalFactor.LauchliOrthogonality.gamma_tilde fp (m + k) m +
    gamma fp m *
      (1 + OrthogonalFactor.LauchliOrthogonality.gamma_tilde fp (m + k) m)

/-- The concrete staged factorization of `A^T` supplies the Givens certificate
    consumed by the adapter. -/
theorem givens_qr_transpose_certificate
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real)
    (hm : 0 < m)
    (hvalidGivens : gammaValid fp 8) :
    OrthogonalFactor.LauchliOrthogonality.GivensQRBackwardError (m + k) m
      (finiteTranspose A)
      (GivensQMethodQ fp m k A hvalidGivens)
      (GivensQMethodRTall fp m k A)
      (OrthogonalFactor.LauchliOrthogonality.gamma_tilde fp (m + k) m) := by
  simpa [GivensQMethodQ, GivensQMethodRTall] using
    (OrthogonalFactor.LauchliOrthogonality.givens_qr_backward_error
      fp (m + k) m (finiteTranspose A) hm
      (Nat.le_add_right m k) hvalidGivens)

/-- Nonnegativity of the complete Givens Q-method row-wise coefficient. -/
theorem GivensQMethodRowwiseCoefficient_nonneg
    (fp : FPModel) (m k : Nat)
    (hvalidGivens : gammaValid fp 8)
    (hvalidTri : gammaValid fp m) :
    0 <= GivensQMethodRowwiseCoefficient fp m k := by
  have hQR :
      0 <= OrthogonalFactor.LauchliOrthogonality.gamma_tilde fp (m + k) m :=
    givens_qr_gamma_tilde_nonneg fp (m + k) m hvalidGivens
  have hTri : 0 <= gamma fp m := gamma_nonneg fp hvalidTri
  unfold GivensQMethodRowwiseCoefficient
  exact add_nonneg hQR
    (mul_nonneg hTri (add_nonneg zero_le_one hQR))

/-- row-wise backward stability of
    the Q method instantiated with concrete staged Givens QR on `A^T`.

    All implementation-side conditions remain visible: positivity of the row
    dimension, Givens kernel validity, computed top-block nonbreakdown, and the
    two triangular-solve gamma-validity conditions.  The output uses the exact
    orthogonal witness attached to the computed factorization certificate. -/
theorem givens_q_method_rowwise_backward_stable
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real)
    (b : Fin m -> Real)
    (hm : 0 < m)
    (hvalidGivens : gammaValid fp 8)
    (hdiag : forall i : Fin m,
      Not (GivensQMethodRTall fp m k A
        (Fin.castAdd k i) i = 0))
    (hvalidTri : gammaValid fp m)
    (hvalidTri2 : gammaValid fp (2 * m)) :
    UndetRowwiseBackwardErrorBounded m (m + k) A b
      (GivensQMethodOutput fp m k A b hvalidGivens)
      (GivensQMethodRowwiseCoefficient fp m k) := by
  simpa [GivensQMethodOutput,
      GivensQMethodRowwiseCoefficient] using
    (q_method_rowwise_backward_stable_of_givens_qr_transpose_certificate
      fp A
      (GivensQMethodQ fp m k A hvalidGivens)
      (GivensQMethodRTall fp m k A)
      b
      (givens_qr_gamma_tilde_nonneg
        fp (m + k) m hvalidGivens)
      (givens_qr_transpose_certificate
        fp A hm hvalidGivens)
      hdiag hvalidTri hvalidTri2)

/-- Printed `omega^R` consequence of the concrete Givens row-wise
    certificate. The right-hand-side perturbation is zero,. -/
theorem givens_q_method_omegaR_le
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real)
    (b : Fin m -> Real)
    (hm : 0 < m)
    (hvalidGivens : gammaValid fp 8)
    (hdiag : forall i : Fin m,
      Not (GivensQMethodRTall fp m k A
        (Fin.castAdd k i) i = 0))
    (hvalidTri : gammaValid fp m)
    (hvalidTri2 : gammaValid fp (2 * m)) :
    RowwiseBackwardErrorOmegaR A b
        (GivensQMethodOutput fp m k A b hvalidGivens) <=
      GivensQMethodRowwiseCoefficient fp m k := by
  exact
    RowwiseBackwardErrorOmegaR_le_of_fixed_b_certificate
      (givens_q_method_rowwise_backward_stable
        fp A b hm hvalidGivens hdiag hvalidTri hvalidTri2)

end NumStability
