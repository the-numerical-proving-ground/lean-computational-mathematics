import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.ErrorAnalysis.Demmel
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Perturbation.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.SubtractionFold
import ComputationalMathematics.Analysis.Summation.ErrorBounds
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.PositiveSemidefiniteEntries.Basic

/-!
# RoundedCholesky ActualClosure

Canonical destination for material split out of
`NumStability.Algorithms.ActualSourceClosure` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

/-- The source diagonal scaling `H = D⁻¹ A D⁻¹`, with
`D = diag(sqrt (aᵢᵢ))`. -/
noncomputable def SourceScaledMatrix {n : ℕ}
    (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => A i j / (Real.sqrt (A i i) * Real.sqrt (A j j))

/-- The literal spectral condition number used in. -/
noncomputable def SourceKappa2 {n : ℕ}
    (A : Fin n → Fin n → ℝ) : ℝ :=
  let H := SourceScaledMatrix A
  opNorm2 H * opNorm2 (nonsingInv n H)

theorem SourceScaledMatrix_isSymPosDef {n : ℕ}
    (A : Fin n → Fin n → ℝ) (hSPD : IsSymPosDef n A) :
    IsSymPosDef n (SourceScaledMatrix A) := by
  let dInv : Fin n → ℝ := fun i => (Real.sqrt (A i i))⁻¹
  have hdInv : ∀ i : Fin n, 0 < dInv i := by
    intro i
    exact inv_pos.mpr (Real.sqrt_pos.mpr (choleskySpd_diag_pos A hSPD i))
  have hcong := isSymPosDef_diagCongr n dInv A hdInv hSPD
  have heq : (fun i j => dInv i * A i j * dInv j) =
      SourceScaledMatrix A := by
    funext i j
    have hi : Real.sqrt (A i i) ≠ 0 :=
      (Real.sqrt_pos.mpr (choleskySpd_diag_pos A hSPD i)).ne'
    have hj : Real.sqrt (A j j) ≠ 0 :=
      (Real.sqrt_pos.mpr (choleskySpd_diag_pos A hSPD j)).ne'
    simp only [dInv, SourceScaledMatrix]
    field_simp [hi, hj]
  rwa [heq] at hcong

theorem SourceScaledMatrix_diag {n : ℕ}
    (A : Fin n → Fin n → ℝ) (hSPD : IsSymPosDef n A) (i : Fin n) :
    SourceScaledMatrix A i i = 1 := by
  have hs : Real.sqrt (A i i) ≠ 0 :=
    (Real.sqrt_pos.mpr (choleskySpd_diag_pos A hSPD i)).ne'
  have hsquare : Real.sqrt (A i i) * Real.sqrt (A i i) = A i i := by
    nlinarith [Real.sq_sqrt (le_of_lt (choleskySpd_diag_pos A hSPD i))]
  rw [SourceScaledMatrix, hsquare]
  exact div_self (ne_of_gt (choleskySpd_diag_pos A hSPD i))

/-- The canonical inverse of the scaled SPD matrix acts as a left inverse on
vectors. -/
theorem SourceScaledMatrix_nonsingInv_action {n : ℕ}
    (A : Fin n → Fin n → ℝ) (hSPD : IsSymPosDef n A)
    (v : Fin n → ℝ) :
    matMulVec n (nonsingInv n (SourceScaledMatrix A))
        (matMulVec n (SourceScaledMatrix A) v) = v := by
  let H := SourceScaledMatrix A
  have hHspd : IsSymPosDef n H := by
    simpa [H] using SourceScaledMatrix_isSymPosDef A hSPD
  have hleft : IsLeftInverse n H (nonsingInv n H) :=
    (isInverse_nonsingInv_of_det_ne_zero n H
      (isSymPosDef_det_ne_zero H hHspd)).1
  have hmat : matMul n (nonsingInv n H) H = idMatrix n := by
    funext i j
    exact hleft i j
  have haction :
      matMulVec n (nonsingInv n H) (matMulVec n H v) = v := by
    funext i
    rw [← matMulVec_matMul n (nonsingInv n H) H v i, hmat]
    exact congrFun (matMulVec_id n v) i
  simpa [H] using haction

/-- The inverse operator norm is bounded by the literal condition number.
The positive dimension assumption supplies a unit diagonal entry of the scaled
matrix, hence `1 ≤ ‖H‖₂`. -/
theorem SourceScaledMatrix_inverse_opNorm2Le_kappa2 {n : ℕ}
    (hn : 0 < n) (A : Fin n → Fin n → ℝ) (hSPD : IsSymPosDef n A) :
    opNorm2Le (nonsingInv n (SourceScaledMatrix A))
      (SourceKappa2 A) := by
  let H := SourceScaledMatrix A
  let Hinv := nonsingInv n H
  let i0 : Fin n := ⟨0, hn⟩
  have hH1 : 1 ≤ opNorm2 H := by
    have hdiag := diag_le_opNorm2Le H (opNorm2 H) (opNorm2Le_opNorm2 H) i0
    simpa [H, i0, SourceScaledMatrix_diag A hSPD i0] using hdiag
  have hInv0 : 0 ≤ opNorm2 Hinv := opNorm2_nonneg Hinv
  have hnorm : opNorm2 Hinv ≤ opNorm2 H * opNorm2 Hinv := by
    nlinarith
  intro v
  calc
    vecNorm2 (matMulVec n Hinv v)
        ≤ opNorm2 Hinv * vecNorm2 v := opNorm2Le_opNorm2 Hinv v
    _ ≤ (opNorm2 H * opNorm2 Hinv) * vecNorm2 v :=
      mul_le_mul_of_nonneg_right hnorm (vecNorm2_nonneg v)
    _ = SourceKappa2 A * vecNorm2 v := by
      simp [SourceKappa2, H, Hinv]

end NumStability
