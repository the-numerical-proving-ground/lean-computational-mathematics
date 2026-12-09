import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.QR.Givens.StoredReplay.RoundedReplay
import ComputationalMathematics.Source.LeastSquares.Underdetermined.OrthogonalSolveBackwardError.RoundedReplay
import ComputationalMathematics.Source.LeastSquares.Underdetermined.RowwiseBackwardError.GivensQMethod.RoundedReplay

/-!
# Rounded

Historical W04 compatibility facade retaining the exact private reverse closure.
-/

--
-- Rounded stored-Givens application endpoint for.



namespace NumStability

/-! ## Stored rotations and their rounded transpose replay -/


































/-! ## Fixed-accumulation application interface -/













































/-! ## Method-independent rounded-Q handoff -/





































































































































































































/--  turns the two fixed-accumulation systems into rowwise backward
stability for the actual supplied output. -/
theorem q_method_fixed_accumulation_rowwise_backward_stable
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real)
    (Q Q_hat : Fin (m + k) -> Fin (m + k) -> Real)
    (R_tall : Fin (m + k) -> Fin m -> Real)
    (b : Fin m -> Real) (x_hat : Fin (m + k) -> Real)
    {etaQR etaQ : Real}
    (hetaQR : 0 <= etaQR)
    (hqr : OrthogonalFactor.HouseholderQRNormwiseBackwardError.HouseholderQRBackwardError
      (m + k) m (finiteTranspose A) Q R_tall etaQR)
    (hdiag : forall i : Fin m,
      Not (R_tall (Fin.castAdd k i) i = 0))
    (hvalidTri : gammaValid fp m)
    (hQerr : HouseholderQRPanelQhatFixedAccumError
      (m + k) Q Q_hat etaQ)
    (hQsmall : etaQ < 1)
    (hgram : Not (Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (hx :
      x_hat = matMulVec (m + k) Q_hat
        (Fin.append
          (fl_forwardSub fp m
            (matTranspose
              (fun i j => R_tall (Fin.castAdd k i) j)) b)
          (0 : Fin k -> Real)))
    (hCondSmall :
      3 *
        (FixedAccumulationRoundedRowwiseCoefficient
            fp m etaQR etaQ *
          Real.sqrt (((m + k : Nat) : Real)) *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) < 1) :
    UndetRowwiseBackwardErrorBounded m (m + k) A b x_hat
      (Real.sqrt 2 *
        FixedAccumulationRoundedRowwiseCoefficient
          fp m etaQR etaQ) := by
  let R_hat : Fin m -> Fin m -> Real := fun i j =>
    R_tall (Fin.castAdd k i) j
  let y1 : Fin m -> Real :=
    fl_forwardSub fp m (matTranspose R_hat) b
  let eta : Real :=
    FixedAccumulationRoundedRowwiseCoefficient fp m etaQR etaQ
  let Aplus : Fin (m + k) -> Fin m -> Real :=
    undetAplusOfGramNonsingInv A
  let rho : Real :=
    eta * Real.sqrt (((m + k : Nat) : Real)) *
      underdeterminedCond2With A Aplus
  have hetaQ : 0 <= etaQ :=
    fixed_accumulation_radius_nonneg hQerr
  have heta : 0 <= eta := by
    exact FixedAccumulationRoundedRowwiseCoefficient_nonneg
      fp m etaQR etaQ hetaQR hetaQ
  have hRight : rectMatMul A Aplus = idMatrix m := by
    simpa [Aplus] using
      rect_pseudoinverse_right_inverse_of_gram_det_ne_zero
        A hgram
  obtain ⟨Q_inv, DeltaR, y, _hleft, _hDeltaR,
      hfirst, hsecond, hrow1, hrow2⟩ :=
    q_method_fixed_accumulation_two_perturbed_systems
      fp A Q Q_hat R_tall b x_hat hqr hdiag hvalidTri hQerr hQsmall hx
  let DeltaA1 : Fin m -> Fin (m + k) -> Real :=
    QMethodDeltaA1 A Q_inv
      (fun i j => R_hat i j + DeltaR i j)
  let DeltaA2 : Fin m -> Fin (m + k) -> Real :=
    QMethodDeltaA2 A Q_hat R_hat
  have hrow1' : forall i : Fin m,
      rectRowNorm2 DeltaA1 i <= eta * rectRowNorm2 A i := by
    simpa [DeltaA1, R_hat, eta] using hrow1
  have hrow2' : forall i : Fin m,
      rectRowNorm2 DeltaA2 i <= eta * rectRowNorm2 A i := by
    simpa [DeltaA2, R_hat, eta] using hrow2
  have hProd1 : rectOpNorm2Le (rectMatMul Aplus DeltaA1) rho := by
    simpa [rho] using
      rectOpNorm2Le_pseudoinverse_product_of_row_bounds
        A DeltaA1 Aplus eta heta hrow1'
  have hProd2 : rectOpNorm2Le (rectMatMul Aplus DeltaA2) rho := by
    simpa [rho] using
      rectOpNorm2Le_pseudoinverse_product_of_row_bounds
        A DeltaA2 Aplus eta heta hrow2'
  have hsmall : 3 * max rho rho < 1 := by
    simpa [rho, eta, Aplus] using hCondSmall
  exact
    rowwise_backward_error_bound_of_pseudoinverse_products
      A Aplus DeltaA1 DeltaA2 b x_hat y rho rho eta hRight
      (by simpa [DeltaA1, R_hat] using hfirst)
      (by simpa [DeltaA2, R_hat] using hsecond)
      hProd1 hProd2 hsmall heta hrow1' hrow2'

/-! ## Staged-Givens specialization -/





























































































































































/-- Rowwise backward stability of the actual rounded stored-Givens output,
conditional only on the explicit per-input application certificate. -/
theorem givens_stored_replay_rowwise_backward_stable
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real) (b : Fin m -> Real)
    (hm : 0 < m)
    (hvalidGivens : gammaValid fp 8)
    (hdiag : forall i : Fin m,
      Not (GivensRoundedRTop fp m k A i i = 0))
    (hvalidTri : gammaValid fp m)
    (hgram : Not (Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (trace : List (StoredGivensRotation (m + k)))
    {etaQ : Real}
    (happ : GivensQMethodApplicationCertificate
      fp m k A b hvalidGivens trace etaQ)
    (hQsmall : etaQ < 1)
    (hCondSmall :
      3 *
        (GivensRoundedRowwiseCoefficient fp m k etaQ *
          Real.sqrt (((m + k : Nat) : Real)) *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) < 1) :
    UndetRowwiseBackwardErrorBounded m (m + k) A b
      (GivensStoredRoundedOutput fp m k A b trace)
      (Real.sqrt 2 *
        GivensRoundedRowwiseCoefficient fp m k etaQ) := by
  have hqr : OrthogonalFactor.HouseholderQRNormwiseBackwardError.HouseholderQRBackwardError
      (m + k) m (finiteTranspose A)
      (GivensQMethodQ fp m k A hvalidGivens)
      (GivensQMethodRTall fp m k A)
      (OrthogonalFactor.LauchliOrthogonality.gamma_tilde fp (m + k) m) :=
    givens_qr_backward_error_to_generic_certificate
      (givens_qr_transpose_certificate
        fp A hm hvalidGivens)
  have hdiag' : forall i : Fin m,
      Not (GivensQMethodRTall fp m k A
        (Fin.castAdd k i) i = 0) := by
    simpa [GivensRoundedRTop] using hdiag
  have hx :
      GivensStoredRoundedOutput fp m k A b trace =
        matMulVec (m + k) happ.Q_hat
          (Fin.append
            (fl_forwardSub fp m
              (matTranspose
                (fun i j => GivensQMethodRTall fp m k A
                  (Fin.castAdd k i) j)) b)
            (0 : Fin k -> Real)) := by
    simpa [GivensStoredRoundedOutput,
      GivensRoundedY1, GivensRoundedRTop] using!
      happ.replay_eq
  simpa [GivensRoundedRowwiseCoefficient] using
    (q_method_fixed_accumulation_rowwise_backward_stable
      fp A
      (GivensQMethodQ fp m k A hvalidGivens)
      happ.Q_hat
      (GivensQMethodRTall fp m k A)
      b (GivensStoredRoundedOutput fp m k A b trace)
      (givens_qr_gamma_tilde_nonneg
        fp (m + k) m hvalidGivens)
      hqr hdiag' hvalidTri happ.fixed hQsmall hgram hx
      (by simpa [GivensRoundedRowwiseCoefficient] using hCondSmall))

/-- Printed `omega^R` consequence for the actual rounded stored-Givens
output. -/
theorem givens_stored_replay_omegaR_le
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real) (b : Fin m -> Real)
    (hm : 0 < m)
    (hvalidGivens : gammaValid fp 8)
    (hdiag : forall i : Fin m,
      Not (GivensRoundedRTop fp m k A i i = 0))
    (hvalidTri : gammaValid fp m)
    (hgram : Not (Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (trace : List (StoredGivensRotation (m + k)))
    {etaQ : Real}
    (happ : GivensQMethodApplicationCertificate
      fp m k A b hvalidGivens trace etaQ)
    (hQsmall : etaQ < 1)
    (hCondSmall :
      3 *
        (GivensRoundedRowwiseCoefficient fp m k etaQ *
          Real.sqrt (((m + k : Nat) : Real)) *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) < 1) :
    RowwiseBackwardErrorOmegaR A b
        (GivensStoredRoundedOutput fp m k A b trace) <=
      Real.sqrt 2 *
        GivensRoundedRowwiseCoefficient fp m k etaQ := by
  exact
    RowwiseBackwardErrorOmegaR_le_of_fixed_b_certificate
      (givens_stored_replay_rowwise_backward_stable
        fp A b hm hvalidGivens hdiag hvalidTri hgram trace happ
        hQsmall hCondSmall)











/-- Strongest executable endpoint available from the current API: once the
single stored-replay bridge is supplied, the concrete trace replay is rowwise
backward stable. -/
theorem givens_stored_replay_rowwise_of_bridge
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real) (b : Fin m -> Real)
    (hm : 0 < m)
    (hvalidGivens : gammaValid fp 8)
    (hdiag : forall i : Fin m,
      Not (GivensRoundedRTop fp m k A i i = 0))
    (hvalidTri : gammaValid fp m)
    (hgram : Not (Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (trace : List (StoredGivensRotation (m + k)))
    {etaQ : Real}
    (hbridge : GivensQMethodStoredReplayBridge
      fp m k A hvalidGivens trace etaQ)
    (hQsmall : etaQ < 1)
    (hCondSmall :
      3 *
        (GivensRoundedRowwiseCoefficient fp m k etaQ *
          Real.sqrt (((m + k : Nat) : Real)) *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) < 1) :
    UndetRowwiseBackwardErrorBounded m (m + k) A b
      (GivensStoredRoundedOutput fp m k A b trace)
      (Real.sqrt 2 *
        GivensRoundedRowwiseCoefficient fp m k etaQ) := by
  let z : Fin (m + k) -> Real :=
    Fin.append (GivensRoundedY1 fp m k A b)
      (0 : Fin k -> Real)
  obtain ⟨Q_hat, hfixed, hreplay⟩ := hbridge z
  let happ : GivensQMethodApplicationCertificate
      fp m k A b hvalidGivens trace etaQ :=
    { Q_hat := Q_hat
      fixed := hfixed
      replay_eq := by simpa [z] using hreplay }
  exact
    givens_stored_replay_rowwise_backward_stable
      fp A b hm hvalidGivens hdiag hvalidTri hgram trace happ
      hQsmall hCondSmall

/-- Printed `omega^R` endpoint under the sole global replay bridge. -/
theorem givens_stored_replay_omegaR_le_of_bridge
    {m k : Nat} (fp : FPModel)
    (A : Fin m -> Fin (m + k) -> Real) (b : Fin m -> Real)
    (hm : 0 < m)
    (hvalidGivens : gammaValid fp 8)
    (hdiag : forall i : Fin m,
      Not (GivensRoundedRTop fp m k A i i = 0))
    (hvalidTri : gammaValid fp m)
    (hgram : Not (Matrix.det
      (rectGram A : Matrix (Fin m) (Fin m) Real) = 0))
    (trace : List (StoredGivensRotation (m + k)))
    {etaQ : Real}
    (hbridge : GivensQMethodStoredReplayBridge
      fp m k A hvalidGivens trace etaQ)
    (hQsmall : etaQ < 1)
    (hCondSmall :
      3 *
        (GivensRoundedRowwiseCoefficient fp m k etaQ *
          Real.sqrt (((m + k : Nat) : Real)) *
          underdeterminedCond2With A (undetAplusOfGramNonsingInv A)) < 1) :
    RowwiseBackwardErrorOmegaR A b
        (GivensStoredRoundedOutput fp m k A b trace) <=
      Real.sqrt 2 *
        GivensRoundedRowwiseCoefficient fp m k etaQ := by
  exact
    RowwiseBackwardErrorOmegaR_le_of_fixed_b_certificate
      (givens_stored_replay_rowwise_of_bridge
        fp A b hm hvalidGivens hdiag hvalidTri hgram trace hbridge
        hQsmall hCondSmall)

end NumStability
