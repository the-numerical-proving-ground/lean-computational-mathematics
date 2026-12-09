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
import ComputationalMathematics.Algorithms.LinearSystems.LU.NonsymmetricPositiveDefinite.Basic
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
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ErrorAnalysis.Basic

/-!
# PositiveDefiniteSymmetricPart Endpoints

Canonical destination for material split out of
the related development by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

/-- setup: `A = A_S + A_K`, symmetric and skew-symmetric
parts. -/
theorem choleskySymmetric_skew_decomposition (n : ℕ)
    (A : Fin n → Fin n → ℝ) :
    ∀ i j : Fin n, A i j = symmetricPart n A i j + skewSymmetricPart n A i j :=
  symmetric_skew_decomposition n A

/-- equivalence: nonsymmetric positive definiteness is the
same as SPD of the symmetric part. -/
theorem choleskyNonsymPosDef_iff_symPartSPD (n : ℕ)
    (A : Fin n → Fin n → ℝ) :
    isNonsymPosDef n A ↔ IsSymPosDef n (symmetricPart n A) :=
  nonsymPosDef_iff_symPartSPD n A

/-- ** GE recursion is well-founded for nonsymmetric-positive-definite
    matrices**: the LU-recursion Schur complement
    `luFirstSchurComplement A = D − c bᵀ/α` of a nonsym-PD matrix is again
    nonsym-PD.  This is exactly the class-closure `nonsym_pd_first_ge_schur`,
    now stated on the `GaussianElimination` scaffold's Schur step, so the
    unpivoted GE/LU recursion (`LUFactSpec.of_firstSchurComplement`) stays in
    the nonsym-PD class at every stage — the base for the `‖|L||U|‖_F`
    stage induction. -/
theorem luFirstSchurComplement_isNonsymPosDef {m : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hA : isNonsymPosDef (m + 1) A) :
    isNonsymPosDef m (luFirstSchurComplement A) :=
  nonsym_pd_first_ge_schur hA

/-- **the relation symmetric part of the Schur complement** (
    oracle consult 4's `Ĥ = Z + kkᵀ/α`): the symmetric part of the LU
    Schur complement equals the Schur complement of the symmetric part
    (`Z`) plus a rank-one term in the skew off-diagonal `k = (b − c)/2`.
    This identifies the `Ĥ` matrix that the stage inequality
    `schur_gram_stage_le` inverts. -/
theorem symPart_luSchur_eq {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℝ) (i j : Fin m) :
    symmetricPart m (luFirstSchurComplement S) i j =
      (symmetricPart (m + 1) S i.succ j.succ -
        symmetricPart (m + 1) S i.succ 0 *
          symmetricPart (m + 1) S 0 j.succ / S 0 0) +
      ((S 0 i.succ - S i.succ 0) / 2) *
        ((S 0 j.succ - S j.succ 0) / 2) / S 0 0 := by
  simp only [symmetricPart, luFirstSchurComplement]
  ring

/-- **the relation parent action on a zero-padded vector**:
    `S·(0,y) = (bᵀy, Dy)` — applying the parent stage matrix `S` to the
    padded vector `(0,y)` gives the pair of the border inner product and
    the interior action, i.e. `Fin.cons (∑ b_j y_j) (Dy)`.  This is the
    `(β, v)` at which `schur_gram_stage_le` is evaluated. -/
theorem S_mulVec_cons0 {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℝ) (y : Fin m → ℝ) :
    matMulVec (m + 1) S (Fin.cons (0 : ℝ) y) =
      Fin.cons (∑ j : Fin m, S 0 j.succ * y j)
        (fun i => ∑ j : Fin m, S i.succ j.succ * y j) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · -- index 0
    show matMulVec (m + 1) S (Fin.cons (0 : ℝ) y) 0 = _
    unfold matMulVec
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
  · -- index i'.succ
    show matMulVec (m + 1) S (Fin.cons (0 : ℝ) y) i'.succ = _
    unfold matMulVec
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]

/-- ** Schur-complement action**: the LU Schur
    complement acts as `Ŝy = Dy − (c/α)·(bᵀy)`.  Since the free `f − k`
    of `schur_gram_stage_le` instantiates to `c = S_{·,0}`, this is
    exactly that lemma's left-hand vector at `β = bᵀy`, `v = Dy`. -/
theorem luSchur_mulVec {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    matMulVec m (luFirstSchurComplement S) y i =
      (∑ j : Fin m, S i.succ j.succ * y j) -
        S i.succ 0 / S 0 0 * (∑ j : Fin m, S 0 j.succ * y j) := by
  unfold matMulVec luFirstSchurComplement
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- / Golub-Van Loan growth-bound interface for exact
LU factors of a nonsymmetric positive-definite matrix. -/
theorem choleskyNonsym_pd_lu_growth_bound (n : ℕ) (hn : 0 < n)
    (A L U : Fin n → Fin n → ℝ)
    (hPD : isNonsymPosDef n A)
    (hLU : LUFactSpec n A L U)
    (κ_AS : ℝ) (hκ : 0 ≤ κ_AS)
    (hbound : frobNormSq (fun i j => ∑ k : Fin n, |L i k| * |U k j|) ≤
      ↑n * κ_AS * frobNormSq A) :
    frobNormSq (fun i j => ∑ k : Fin n, |L i k| * |U k j|) ≤
      ↑n * κ_AS * frobNormSq A :=
  nonsym_pd_lu_growth_bound n hn A L U hPD hLU κ_AS hκ hbound

end NumStability
