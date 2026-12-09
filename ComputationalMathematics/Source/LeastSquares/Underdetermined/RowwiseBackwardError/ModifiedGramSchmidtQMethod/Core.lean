import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Factorization.Spec
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Solve.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.RankGeometry
import ComputationalMathematics.Algorithms.LinearSystems.QR.GramSchmidt
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.BackwardError.Rowwise.UnderdeterminedSolve
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.MinimumNorm.Specifications.UnderdeterminedSpec
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.QR.Foundations.UnderdeterminedSolve
import ComputationalMathematics.Algorithms.LinearSystems.Underdetermined.QR.ModifiedGramSchmidt.CorrectedRecurrence.Core
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.InversePerturbation
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Normwise
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.PerturbationTheory
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.OrthogonalFactorizations.ElementaryTransformations
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve
import ComputationalMathematics.Source.LeastSquares.Underdetermined.Methods.MethodComparison.Core

/-!
# Modified Gram Schmidt Q Method

W04 semantic leaf; declaration commands are preserved byte-for-byte from C0006.
-/

--
-- unnumbered MGS discussion in.



namespace NumStability

open scoped BigOperators

noncomputable section

/-! ## The displayed comparison bound -/




































































/-! ## Naive forward formation and its two exact error channels -/











































































































































































































































































/-! ## The corrected backward recurrence -/


































































/-! ## Rowwise stability handoff -/



























/-- The combined corrected-MGS certificate yields exactly the rowwise
    backward-error predicate used by. -/
theorem mgs_corrected_rowwise_backward_stable {m n : Nat}
    {A : Fin m -> Fin n -> Real} {b : Fin m -> Real}
    {Qhat : Fin n -> Fin m -> Real} {Rrepair : Fin m -> Fin m -> Real}
    {Qrepair DeltaAT : Fin n -> Fin m -> Real}
    {y : Fin m -> Real} {state : Fin (m + 1) -> Fin n -> Real}
    {xhat : Fin n -> Real} {eta : Real}
    (hcert : MGSCorrectedRowwiseCertificate
      A b Qhat Rrepair Qrepair DeltaAT y state xhat eta) :
    UndetRowwiseBackwardErrorBounded m n A b xhat eta := by
  rcases hcert.right_inverse with ⟨Rinv, hRight⟩
  have hfactor :
      finiteTranspose
          (fun i j => A i j + finiteTranspose DeltaAT i j) =
        matMulRect n m m Qrepair Rrepair := by
    ext i j
    simpa [finiteTranspose] using hcert.factor i j
  have hminQ :
      RectMinNormSolution m n
        (fun i j => A i j + finiteTranspose DeltaAT i j) b
        (MGSNaiveFormation Qrepair y) :=
    mgs_economy_qr_min_norm
      (fun i j => A i j + finiteTranspose DeltaAT i j) b
      Qrepair Rrepair Rinv y hfactor hcert.triangular_solve
      hcert.orthonormal hRight
  have hmin :
      RectMinNormSolution m n
        (fun i j => A i j + finiteTranspose DeltaAT i j) b xhat := by
    rw [hcert.repaired_output]
    exact hminQ
  have hrows :=
    row_bounds_of_transposed_qr_column_bounds
      (finiteTranspose A) DeltaAT hcert.column_bound
  have hrow : forall i : Fin m,
      rectRowNorm2 (finiteTranspose DeltaAT) i <=
        eta * rectRowNorm2 A i := by
    intro i
    simpa only [finiteTranspose_finiteTranspose] using hrows i
  exact rowwise_backward_error_bound_witness
    m n A (finiteTranspose DeltaAT) b xhat eta
    hcert.eta_nonneg hmin hrow













































/-- Exact-solve specialization that reuses the MGS certificate.
    The compatibility hypothesis is precisely the corrected-recurrence
    stability fact not present in the current rounded MGS infrastructure. -/
theorem mgs_corrected_rowwise_backward_stable_of_mgs_repair
    {m n : Nat} {A : Fin m -> Fin n -> Real} {b : Fin m -> Real}
    {Qhat : Fin n -> Fin m -> Real} {Rhat : Fin m -> Fin m -> Real}
    {y : Fin m -> Real} {state : Fin (m + 1) -> Fin n -> Real}
    {xhat : Fin n -> Real}
    {c1 c2 c3 u normA kappaA higherOrder : Real}
    (hMGS : ModifiedGramSchmidtBackwardError n m
      (finiteTranspose A) Qhat Rhat
      c1 c2 c3 u normA kappaA higherOrder)
    (hrec : MGSCorrectedBackwardRecurrence Qhat y state xhat)
    (hsolve : rectMatMulVec (finiteTranspose Rhat) y = b)
    (hRight : Exists fun Rinv : Fin m -> Fin m -> Real =>
      IsRightInverse m Rhat Rinv)
    (heta : 0 <= c3 * u)
    (hcompat : MGSCorrectedMGSRepairCompatibility hMGS y xhat) :
    UndetRowwiseBackwardErrorBounded m n A b xhat (c3 * u) := by
  rcases hcompat with
    ⟨Qrepair, DeltaAT, hQ, hfactor, hcolumn, houtput⟩
  let hcert : MGSCorrectedRowwiseCertificate
      A b Qhat Rhat Qrepair DeltaAT y state xhat (c3 * u) :=
    { recurrence := hrec
      upper := hMGS.upper
      orthonormal := hQ
      factor := hfactor
      triangular_solve := hsolve
      right_inverse := hRight
      repaired_output := houtput
      column_bound := hcolumn
      eta_nonneg := heta }
  exact mgs_corrected_rowwise_backward_stable hcert

end

end NumStability
