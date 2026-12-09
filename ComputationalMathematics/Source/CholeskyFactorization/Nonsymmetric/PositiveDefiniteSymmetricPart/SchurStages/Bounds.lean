import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.Cholesky.CholeskyDemmel
import ComputationalMathematics.Algorithms.Cholesky.CholeskyFl
import ComputationalMathematics.Algorithms.Cholesky.CholeskyNonsym
import ComputationalMathematics.Algorithms.Cholesky.CholeskySpec
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.ErrorAnalysis.Certificates
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.Perturbation.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.KahanMatrix
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.ScaledStage
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseAbsolute.Basic
import ComputationalMathematics.Analysis.MatrixNorms.SpectralExtrema.Basic
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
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
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.AbsoluteFactorBounds.AbsoluteFactorNorm.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.Mathias.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Complex.ComplexPositiveDefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PivotSequenceStability.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.CompletePivotingBound
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.PositiveSemidefiniteEntries.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.UnpivotedGrowth.Basic
import ComputationalMathematics.Source.CholeskyFactorization.PositiveSemidefinite.LeadingMinorsCounterexample.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Exact.Factorization.Basic
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ErrorAnalysis.Basic
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Existence
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.SchurComplement
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Termination
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.WNormBound
import ComputationalMathematics.Source.CholeskyFactorization.Nonsymmetric.PositiveDefiniteSymmetricPart.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.RoundedCholesky.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Rounded.Success.FailureVacuity.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.ComponentwisePerturbation.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.ErrorAnalysis.NormwiseDiscrepancy.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.Endpoints
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.CompletePivoting.CompletePivotedPSD.PsdErrorAnalysis

/-!
# Bounds

Canonical destination for 4 declaration(s) relocated from
the related development during wave R04. Declaration names, kinds, signatures and
visibilities are unchanged; authored-private declarations keep their
names and change only their mangled module owner, per the reviewed
B0008 private-normalization map.
-/

open scoped BigOperators

namespace NumStability

/-- prose**: leading principal submatrices of a matrix with
positive definite symmetric part are again in that class. -/
theorem nonsym_pd_leading_principal (n : ℕ)
    (A : Fin n → Fin n → ℝ) (hA : isNonsymPosDef n A)
    (k : ℕ) (hk : k ≤ n) :
    isNonsymPosDef k
      (fun i j => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) :=
  nonsymPosDef_leading_principal hA k hk

/-- **the relation per-stage quadratic-form monotonicity**: the
    `hstage` hypothesis of `stage_maxEigenvalue_le`, discharged end-to-end for a
    genuine nonsymmetric-positive-definite stage `S`.  With `H = sym(S)` and
    `Ĥ = sym(Ŝ)` (`Ŝ = luFirstSchurComplement S`) and their symmetric inverses,
    the stage Gram form never exceeds the parent trailing-block Gram form:
    `(Ŝy)ᵀĤ⁻¹(Ŝy) ≤ (S·(0,y))ᵀH⁻¹(S·(0,y))`.  Threads `schur_gram_stage_le`
    through the alignment lemmas `luSchur_mulVec`,
    `S_mulVec_cons0`, `symPart_luSchur_eq`, and the
    positive-semidefinite inverse fact `spd_inv_quadForm_nonneg`. -/
theorem stage_quadForm_le {m : ℕ}
    (S : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hS : isNonsymPosDef (m + 1) S)
    (Hinv : Fin (m + 1) → Fin (m + 1) → ℝ)
    (Hhatinv : Fin m → Fin m → ℝ)
    (hHinvRight : IsRightInverse (m + 1) (symmetricPart (m + 1) S) Hinv)
    (hHhatinvRight :
      IsRightInverse m (symmetricPart m (luFirstSchurComplement S)) Hhatinv)
    (y : Fin m → ℝ) :
    (∑ p : Fin m, matMulVec m (luFirstSchurComplement S) y p *
        matMulVec m Hhatinv
          (matMulVec m (luFirstSchurComplement S) y) p) ≤
      ∑ p : Fin (m + 1),
        matMulVec (m + 1) S (Fin.cons 0 y) p *
        matMulVec (m + 1) Hinv (matMulVec (m + 1) S (Fin.cons 0 y)) p := by
  set H : Fin (m + 1) → Fin (m + 1) → ℝ := symmetricPart (m + 1) S with hHdef
  set Hhat : Fin m → Fin m → ℝ :=
    symmetricPart m (luFirstSchurComplement S) with hHhatdef
  have hα : (0 : ℝ) < S 0 0 := nonsymPosDef_diag_pos hS 0
  have hsqrtα : Real.sqrt (S 0 0) * Real.sqrt (S 0 0) = S 0 0 :=
    Real.mul_self_sqrt hα.le
  have hkk : ∀ a b : ℝ,
      a / Real.sqrt (S 0 0) * (b / Real.sqrt (S 0 0)) = a * b / S 0 0 := by
    intro a b; rw [div_mul_div_comm, hsqrtα]
  have hHspd : IsSymPosDef (m + 1) H :=
    (nonsymPosDef_iff_symPartSPD (m + 1) S).mp hS
  set Z : Fin m → Fin m → ℝ :=
    fun i j => H i.succ j.succ - H 0 i.succ * H 0 j.succ / S 0 0 with hZdef
  have hZspd : IsSymPosDef m Z := by
    have h0 := spd_schur_complement_isSymPosDef H hHspd
    have heq : H 0 0 = S 0 0 := by rw [hHdef]; unfold symmetricPart; ring
    simp only [heq] at h0
    rw [hZdef]; exact h0
  obtain ⟨Zinv, hZinvSym, hZright, hZleft⟩ := spd_inverse_exists Z hZspd
  have hβv := schur_gram_stage_le (S 0 0) hα
      (fun i => H 0 i.succ)
      (fun i => (S 0 i.succ - S i.succ 0) / 2)
      (fun i j => H i.succ j.succ)
      H Hinv Z Zinv Hhat Hhatinv
      (by rw [hHdef]; unfold symmetricPart; ring)
      (fun _ => rfl)
      (fun i => by rw [hHdef]; exact symmetricPart_symmetric (m + 1) S i.succ 0)
      (fun _ _ => rfl)
      (fun _ _ => by rw [hZdef])
      hZinvSym
      (fun vv => matMulVec_of_isRightInverse Zinv Z hZleft vv)
      (spd_inv_quadForm_nonneg Z Zinv hZspd hZright
        (fun j => (S 0 j.succ - S j.succ 0) / 2 / Real.sqrt (S 0 0)))
      (fun i j => by
        rw [hHhatdef, symPart_luSchur_eq, hZdef, hHdef]
        simp only []
        rw [hkk, symmetricPart_symmetric (m + 1) S i.succ 0])
      (∑ j : Fin m, S 0 j.succ * y j)
      (fun i => ∑ j : Fin m, S i.succ j.succ * y j)
      (matMulVec_of_isRightInverse H Hinv hHinvRight _)
      (matMulVec_of_isRightInverse Hhat Hhatinv hHhatinvRight _)
  have hR : matMulVec (m + 1) S (Fin.cons 0 y)
      = Fin.cons (∑ j : Fin m, S 0 j.succ * y j)
          (fun i => ∑ j : Fin m, S i.succ j.succ * y j) :=
    S_mulVec_cons0 S y
  have hL : matMulVec m (luFirstSchurComplement S) y
      = (fun i => (∑ j : Fin m, S i.succ j.succ * y j)
          - (∑ j : Fin m, S 0 j.succ * y j) / S 0 0
            * (H 0 i.succ - (S 0 i.succ - S i.succ 0) / 2)) := by
    funext i
    rw [luSchur_mulVec, hHdef]
    unfold symmetricPart
    ring
  rw [hR, hL]
  exact hβv

/-- **the relation operator-norm single-stage decrease**: for a
    genuine nonsymmetric-positive-definite stage `S`, the maximum eigenvalue of
    the child stage Gram `Q(Ŝ) = Ŝᵀ Ĥ⁻¹ Ŝ` (`Ŝ = luFirstSchurComplement S`,
    `Ĥ = sym Ŝ`) is at most that of the parent stage Gram `Q(S) = Sᵀ H⁻¹ S`
    (`H = sym S`).  Composes the per-stage quadratic-form monotonicity
    `stage_quadForm_le` (as the `hstage` of `stage_maxEigenvalue_le`,
    giving `λ_max(Q(Ŝ)) ≤ λ_max(Q₂₂)`) with the trailing-block interlacing
    `finiteMaxEigenvalue_trailing_principal_le` (`λ_max(Q₂₂) ≤ λ_max(Q(S))`).
    This is the operator-norm step chained by the GE stage induction. -/
theorem stage_operator_le {m : ℕ} (hm : 0 < m)
    (S : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hS : isNonsymPosDef (m + 1) S)
    (Hinv : Fin (m + 1) → Fin (m + 1) → ℝ)
    (Hhatinv : Fin m → Fin m → ℝ)
    (hHinvSym : ∀ i j, Hinv i j = Hinv j i)
    (hHhatinvSym : ∀ i j, Hhatinv i j = Hhatinv j i)
    (hHinvRight : IsRightInverse (m + 1) (symmetricPart (m + 1) S) Hinv)
    (hHhatinvRight :
      IsRightInverse m (symmetricPart m (luFirstSchurComplement S)) Hhatinv) :
    finiteMaxEigenvalue hm
        (matMul m (matMul m (fun a b => luFirstSchurComplement S b a) Hhatinv)
          (luFirstSchurComplement S))
        (gram_conj_isSymm Hhatinv (luFirstSchurComplement S) hHhatinvSym) ≤
      finiteMaxEigenvalue (Nat.succ_pos m)
        (matMul (m + 1) (matMul (m + 1) (fun a b => S b a) Hinv) S)
        (gram_conj_isSymm Hinv S hHinvSym) := by
  have hstep := stage_maxEigenvalue_le hm S Hinv (luFirstSchurComplement S)
      Hhatinv hHinvSym hHhatinvSym
      (fun y => stage_quadForm_le S hS Hinv Hhatinv
        hHinvRight hHhatinvRight y)
  have htrail := finiteMaxEigenvalue_trailing_principal_le m hm
      (matMul (m + 1) (matMul (m + 1) (fun a b => S b a) Hinv) S)
      (gram_conj_isSymm Hinv S hHinvSym)
      (fun i j => gram_conj_isSymm Hinv S hHinvSym i.succ j.succ)
  exact le_trans hstep htrail

/-- **the relation self-contained operator-norm single-stage decrease** (
    the induction-ready form of `stage_operator_le` whose
    only hypothesis is that the stage `S` is nonsymmetric positive definite.
    The symmetric inverses `H⁻¹ = sym(S)⁻¹` and `Ĥ⁻¹ = sym(luSchur S)⁻¹` are
    produced internally by `spd_inverse_exists` (the symmetric parts are SPD via
    `nonsymPosDef_iff_symPartSPD`, and `luFirstSchurComplement S` stays nonsym-PD
    via `luFirstSchurComplement_isNonsymPosDef`), so a GE stage
    induction can chain the decrease `λ_max(Q(Ŝ)) ≤ λ_max(Q(S))` across the
    Schur-complement recursion without threading inverse data by hand. -/
theorem stage_operator_le_exists {m : ℕ} (hm : 0 < m)
    (S : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hS : isNonsymPosDef (m + 1) S) :
    ∃ (Hinv : Fin (m + 1) → Fin (m + 1) → ℝ)
      (Hhatinv : Fin m → Fin m → ℝ)
      (hHinvSym : ∀ i j, Hinv i j = Hinv j i)
      (hHhatinvSym : ∀ i j, Hhatinv i j = Hhatinv j i),
      finiteMaxEigenvalue hm
          (matMul m
            (matMul m (fun a b => luFirstSchurComplement S b a) Hhatinv)
            (luFirstSchurComplement S))
          (gram_conj_isSymm Hhatinv (luFirstSchurComplement S) hHhatinvSym) ≤
        finiteMaxEigenvalue (Nat.succ_pos m)
          (matMul (m + 1) (matMul (m + 1) (fun a b => S b a) Hinv) S)
          (gram_conj_isSymm Hinv S hHinvSym) := by
  obtain ⟨Hinv, hHinvSym, hHinvRight, _⟩ :=
    spd_inverse_exists (symmetricPart (m + 1) S)
      ((nonsymPosDef_iff_symPartSPD (m + 1) S).mp hS)
  obtain ⟨Hhatinv, hHhatinvSym, hHhatinvRight, _⟩ :=
    spd_inverse_exists (symmetricPart m (luFirstSchurComplement S))
      ((nonsymPosDef_iff_symPartSPD m (luFirstSchurComplement S)).mp
        (luFirstSchurComplement_isNonsymPosDef S hS))
  exact ⟨Hinv, Hhatinv, hHinvSym, hHhatinvSym,
    stage_operator_le hm S hS Hinv Hhatinv hHinvSym hHhatinvSym
      hHinvRight hHhatinvRight⟩

end NumStability
