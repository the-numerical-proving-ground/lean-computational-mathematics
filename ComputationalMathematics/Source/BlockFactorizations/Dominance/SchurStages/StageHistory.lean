import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.BlockMatrices
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.DiagonalDominance
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.Factorization
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseMaximum
import ComputationalMathematics.Source.BlockFactorizations.ErrorAnalysis.UpperFactorNorm
import ComputationalMathematics.Source.BlockFactorizations.Foundations.NormConventions
import ComputationalMathematics.Source.BlockFactorizations.Dominance.NormAndSchurBounds.SchurStageAnalysis

/-!
# Stage History

This module formalizes the statements for
`.StageHistory`.
-/

namespace NumStability

open scoped BigOperators
open scoped Matrix
open Filter Asymptotics


-- ============================================================
--    certificate bridges
-- ============================================================

/--
    finite max-entry history bound for the concrete Schur-stage block table.

    This is a proof object for the recursive growth route: it records the
    largest block max-entry norm among the finitely many concrete stages
    `0, ..., m`.  It is not itself the final recursive LU theorem. -/
noncomputable def stageHistoryBound {m r : ℕ}
    (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) : ℝ :=
  Finset.sup' (Finset.univ : Finset (Fin (m + 1)))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos m⟩⟩)
    (fun k : Fin (m + 1) =>
      blockMaxNorm hm hr
        (fun i j => schurStageBlock A pivotInv k.val i j))

/-- The finite stage-history bound contains each recorded stage. -/
theorem stageHistoryBound_contains_stage {m r : ℕ}
    (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (k : ℕ) (hk : k ≤ m) :
    blockMaxNorm hm hr
        (fun i j => schurStageBlock A pivotInv k i j) ≤
      stageHistoryBound hm hr A pivotInv := by
  unfold stageHistoryBound
  simpa using
    (Finset.le_sup'
      (fun K : Fin (m + 1) =>
        blockMaxNorm hm hr
          (fun i j =>
            schurStageBlock A pivotInv K.val i j))
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (m + 1))))

/-- The finite stage-history bound contains the input block
    matrix, which is stage zero. -/
theorem stageHistoryBound_contains_initial {m r : ℕ}
    (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    blockMaxNorm hm hr A ≤
      stageHistoryBound hm hr A pivotInv := by
  simpa [schurStageBlock] using
    stageHistoryBound_contains_stage
      hm hr A pivotInv 0 (Nat.zero_le m)

/-- The finite stage-history bound is nonnegative. -/
lemma stageHistoryBound_nonneg {m r : ℕ}
    (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    0 ≤ stageHistoryBound hm hr A pivotInv := by
  exact le_trans (blockMaxNorm_nonneg hm hr A)
    (stageHistoryBound_contains_initial
      hm hr A pivotInv)

/-- The finite stage-history bound contains the upper factor
    assembled from the recorded stages. -/
theorem stageHistoryBound_contains_upperFromStages
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    blockMaxNorm hm hr
        (upperFromStages A pivotInv) ≤
      stageHistoryBound hm hr A pivotInv := by
  apply blockMaxNorm_le_of_entry_abs_le
  intro i j s t
  by_cases hij : i.val ≤ j.val
  · have hentry :
        |schurStageBlock A pivotInv i.val i j s t| ≤
          maxEntryNorm hr
            (schurStageBlock A pivotInv i.val i j) :=
      entry_le_maxEntryNorm hr
        (schurStageBlock A pivotInv i.val i j) s t
    have hblock :
        maxEntryNorm hr
            (schurStageBlock A pivotInv i.val i j) ≤
          blockMaxNorm hm hr
            (fun p q =>
              schurStageBlock A pivotInv i.val p q) :=
      block_le_blockMaxNorm hm hr
        (fun p q =>
          schurStageBlock A pivotInv i.val p q) i j
    have hstage :
        blockMaxNorm hm hr
            (fun p q =>
              schurStageBlock A pivotInv i.val p q) ≤
          stageHistoryBound hm hr A pivotInv :=
      stageHistoryBound_contains_stage
        hm hr A pivotInv i.val (Nat.le_of_lt i.isLt)
    calc
      |upperFromStages A pivotInv i j s t|
          = |schurStageBlock A pivotInv i.val i j s t| := by
            simp [upperFromStages, hij]
      _ ≤ maxEntryNorm hr
            (schurStageBlock A pivotInv i.val i j) :=
            hentry
      _ ≤ blockMaxNorm hm hr
            (fun p q =>
              schurStageBlock A pivotInv i.val p q) :=
            hblock
      _ ≤ stageHistoryBound hm hr A pivotInv :=
            hstage
  · have hji : j.val < i.val := Nat.lt_of_not_ge hij
    have hzero :
        upperFromStages A pivotInv i j = zeroBlock r :=
      upperFromStages_lower_zero A pivotInv i j hji
    calc
      |upperFromStages A pivotInv i j s t| = 0 := by
        simp [hzero, zeroBlock]
      _ ≤ stageHistoryBound hm hr A pivotInv :=
        stageHistoryBound_nonneg hm hr A pivotInv

/-- Constant matrix carrying the finite stage-history bound.

    This gives the max-entry growth-factor API an honest matrix-valued object
    whose norm is exactly the finite stage-history bound. -/
noncomputable def stageHistoryGrowthMatrix
    {N m r : ℕ} (_hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    Fin N → Fin N → ℝ :=
  fun _ _ => stageHistoryBound hm hr A pivotInv

/-- The stage-history growth matrix has max-entry norm equal to the finite
     stage-history bound. -/
theorem stageHistoryGrowthMatrix_maxEntryNorm
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) =
      stageHistoryBound hm hr A pivotInv := by
  let C : ℝ := stageHistoryBound hm hr A pivotInv
  have hC : 0 ≤ C := by
    simpa [C] using stageHistoryBound_nonneg hm hr A pivotInv
  apply le_antisymm
  · have hrect :
        maxEntryNormRect hN hN
            (stageHistoryGrowthMatrix hN hm hr A pivotInv) ≤
          C := by
      apply maxEntryNormRect_le_of_entry_abs_le
      intro i j
      simp [stageHistoryGrowthMatrix, C, abs_of_nonneg hC]
    simpa [maxEntryNormRect_eq_maxEntryNorm hN, C] using hrect
  · have hentry :=
      entry_le_maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv)
        (⟨0, hN⟩ : Fin N) (⟨0, hN⟩ : Fin N)
    simpa [stageHistoryGrowthMatrix, C, abs_of_nonneg hC]
      using hentry

/-- The stage-history growth matrix dominates the input block matrix in the
    block max norm. -/
theorem stageHistoryGrowthMatrix_contains_initial
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    blockMaxNorm hm hr A ≤
      maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) := by
  rw [stageHistoryGrowthMatrix_maxEntryNorm]
  exact stageHistoryBound_contains_initial hm hr A pivotInv

/-- The stage-history growth matrix dominates every recorded concrete
     Schur stage in the block max norm. -/
theorem stageHistoryGrowthMatrix_contains_stage
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (k : ℕ) (hk : k ≤ m) :
    blockMaxNorm hm hr
        (fun i j => schurStageBlock A pivotInv k i j) ≤
      maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) := by
  rw [stageHistoryGrowthMatrix_maxEntryNorm]
  exact
    stageHistoryBound_contains_stage
      hm hr A pivotInv k hk

/-- The stage-history growth matrix dominates the upper factor
    assembled from the recorded stages. -/
theorem stageHistoryGrowthMatrix_contains_upperFromStages
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    blockMaxNorm hm hr
        (upperFromStages A pivotInv) ≤
      maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) := by
  rw [stageHistoryGrowthMatrix_maxEntryNorm]
  exact
    stageHistoryBound_contains_upperFromStages
      hm hr A pivotInv

/-- The finite stage-history growth matrix dominates the
    ordinary `Fin (m*r)` flattening of the input block matrix. -/
theorem stageHistoryGrowthMatrix_contains_flat_initial
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ)) :
    maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A) ≤
      maxEntryNorm (Nat.mul_pos hm hr)
        (stageHistoryGrowthMatrix
          (Nat.mul_pos hm hr) hm hr A pivotInv) := by
  rw [maxEntryNorm_blockMatrixFlatFin_eq_blockMaxNorm]
  exact
    stageHistoryGrowthMatrix_contains_initial
      (Nat.mul_pos hm hr) hm hr A pivotInv

/-- Any scalar submatrix whose entries are drawn from a recorded
    Schur stage is dominated by the finite stage-history growth matrix. -/
theorem stageHistoryGrowthMatrix_contains_stage_submatrix
    {N m r s : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (k : ℕ) (hk : k ≤ m)
    (S : Matrix (Fin s) (Fin s) ℝ)
    (rowBlock colBlock : Fin s → Fin m)
    (rowLocal colLocal : Fin s → Fin r)
    (hS : ∀ i j : Fin s,
      S i j =
        schurStageBlock A pivotInv k
          (rowBlock i) (colBlock j) (rowLocal i) (colLocal j)) :
    maxEntryNormRect hs hs S ≤
      maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) := by
  apply maxEntryNormRect_le_of_entry_abs_le
  intro i j
  rw [hS i j]
  exact le_trans
    (block_entry_abs_le_blockMaxNorm hm hr
      (fun p q =>
        schurStageBlock A pivotInv k p q)
      (rowBlock i) (colBlock j) (rowLocal i) (colLocal j))
    (stageHistoryGrowthMatrix_contains_stage
      hN hm hr A pivotInv k hk)

/-- Tail block table of a recorded Schur stage, with an
    arbitrary source-to-full-block-index embedding for the tail. -/
noncomputable def schurStageTailBlock
    {m r b : ℕ}
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (k : ℕ) (tail : Fin b → Fin m) :
    Fin b → Fin b → (Fin r → Fin r → ℝ) :=
  fun i j => schurStageBlock A pivotInv k (tail i) (tail j)

@[simp] theorem schurStageTailBlock_apply
    {m r b : ℕ}
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (k : ℕ) (tail : Fin b → Fin m)
    (i j : Fin b) :
    schurStageTailBlock A pivotInv k tail i j =
      schurStageBlock A pivotInv k (tail i) (tail j) := rfl

/-- The finite stage-history growth matrix dominates the
    standard scalar flattening of any block tail cut out of a recorded stage. -/
theorem stageHistoryGrowthMatrix_contains_flat_stage_tail
    {N m r b : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hb : 0 < b)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (k : ℕ) (hk : k ≤ m)
    (tail : Fin b → Fin m) :
    maxEntryNorm (Nat.mul_pos hb hr)
        (blockMatrixFlatFin
          (schurStageTailBlock A pivotInv k tail)) ≤
      maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) := by
  rw [maxEntryNorm_blockMatrixFlatFin_eq_blockMaxNorm hb hr]
  exact le_trans
    (blockMaxNorm_le_of_entry_abs_le hb hr
      (schurStageTailBlock A pivotInv k tail)
      (blockMaxNorm hm hr
        (fun p q => schurStageBlock A pivotInv k p q))
      (by
        intro i j s t
        exact
          block_entry_abs_le_blockMaxNorm hm hr
            (fun p q => schurStageBlock A pivotInv k p q)
            (tail i) (tail j) s t))
    (stageHistoryGrowthMatrix_contains_stage
      hN hm hr A pivotInv k hk)

/-- Active-stage max-entry bounds extend to every block of every recorded
    function-block Schur stage.

     carries inactive blocks forward, so an active-block theorem
    for each stage bounds the total finite stage table by induction. -/
theorem stageBlock_bound_of_active_bound
    {m r : ℕ} (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    {C : ℝ}
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageBlock A pivotInv k i j) ≤ C) :
    ∀ k : ℕ, k ≤ m → ∀ i j : Fin m,
      maxEntryNorm hr
        (schurStageBlock A pivotInv k i j) ≤ C := by
  intro k hk
  induction k with
  | zero =>
      intro i j
      exact hActive 0 i j (Nat.zero_le m) (Nat.zero_le i.val) (Nat.zero_le j.val)
  | succ k ih =>
      intro i j
      by_cases hactive : k + 1 ≤ i.val ∧ k + 1 ≤ j.val
      · exact hActive (k + 1) i j hk hactive.1 hactive.2
      · have hklt : k < m := Nat.lt_of_succ_le hk
        have hnot_lt : ¬(k < i.val ∧ k < j.val) := by
          intro hlt
          exact hactive ⟨Nat.succ_le_of_lt hlt.1, Nat.succ_le_of_lt hlt.2⟩
        have hstage :
            schurStageBlock A pivotInv (k + 1) i j =
              schurStageBlock A pivotInv k i j := by
          simp [schurStageBlock, hklt, hnot_lt]
        simpa [hstage] using ih (Nat.le_of_succ_le hk) i j

/-- Active-stage max-entry bounds give a block-max bound for one total
    function-block Schur stage. -/
theorem stage_blockMaxNorm_bound_of_active_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    {C : ℝ}
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageBlock A pivotInv k i j) ≤ C)
    (k : ℕ) (hk : k ≤ m) :
    blockMaxNorm hm hr
        (fun i j => schurStageBlock A pivotInv k i j) ≤
      C := by
  apply blockMaxNorm_le_of_entry_abs_le
  intro i j s t
  exact le_trans
    (entry_le_maxEntryNorm hr
      (schurStageBlock A pivotInv k i j) s t)
    (stageBlock_bound_of_active_bound
      hr A pivotInv hActive k hk i j)

/-- A uniform bound on each recorded function-block Schur stage controls the
    finite stage-history bound. -/
theorem stageHistoryBound_le_of_stage_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    {C : ℝ}
    (hStage : ∀ k : ℕ, k ≤ m →
      blockMaxNorm hm hr
          (fun i j => schurStageBlock A pivotInv k i j) ≤
        C) :
    stageHistoryBound hm hr A pivotInv ≤ C := by
  unfold stageHistoryBound
  apply Finset.sup'_le
  intro K _hK
  exact hStage K.val (Nat.le_of_lt_succ K.isLt)

/-- Active-stage max-entry bounds control the max-entry norm of the finite
    function-block stage-history growth object. -/
theorem stageHistoryGrowthMatrix_le_of_active_bound
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    {C : ℝ}
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageBlock A pivotInv k i j) ≤ C) :
    maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) ≤
      C := by
  rw [stageHistoryGrowthMatrix_maxEntryNorm]
  exact
    stageHistoryBound_le_of_stage_bound hm hr A pivotInv
      (fun k hk =>
        stage_blockMaxNorm_bound_of_active_bound
          hm hr A pivotInv hActive k hk)

/-- and:
    the function-block stage-history growth object is bounded by `2‖A‖` once
    the active-stage `2‖A‖` theorem has been proved for every active block. -/
theorem stageHistoryGrowthMatrix_le_two_of_active_stage_bound
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageBlock A pivotInv k i j) ≤
          2 * blockMaxNorm hm hr A) :
    maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) ≤
      2 * blockMaxNorm hm hr A :=
  stageHistoryGrowthMatrix_le_of_active_bound
    hN hm hr A pivotInv hActive

/--
    active-stage `2‖A‖` bounds imply `ρ_n <= 2` for the finite function-block
    stage-history growth factor. -/
theorem stageHistoryGrowthFactor_le_two_of_active_stage_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (hActive : ∀ k : ℕ, ∀ i j : Fin m, k ≤ m → k ≤ i.val → k ≤ j.val →
      maxEntryNorm hr
        (schurStageBlock A pivotInv k i j) ≤
          2 * blockMaxNorm hm hr A) :
    growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
        (stageHistoryGrowthMatrix
          (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
      2 := by
  exact
    growthFactorEntry_le_of_maxEntryNorm_le_mul (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
      (stageHistoryGrowthMatrix
        (Nat.mul_pos hm hr) hm hr A pivotInv)
      hApos
      (by
        rw [maxEntryNorm_blockMatrixFlatFin_eq_blockMaxNorm hm hr A]
        exact
          stageHistoryGrowthMatrix_le_two_of_active_stage_bound
            (Nat.mul_pos hm hr) hm hr A pivotInv hActive)

/--
    direct one-sided-certificate route to the finite function-block
    stage-history norm bound.

    This is the direct-certificate companion to the source-table route: once
    the concrete `diagLowerCert` certificate satisfies
    `gamma_k <= ‖pivotInv_k‖⁻¹` on active pivots, the finite stage-history
    growth matrix is bounded by `2 * ‖A‖` without introducing an auxiliary
    source inverse-bound table. -/
theorem stageHistoryGrowthMatrix_le_two_of_column_bdd_diag_lower
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (invDiagBound : Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hDiagLower : SchurStageActivePivotInvDiagLower
      (blockLUSchurStepDiagLowerCert invDiagBound A pivotInv)
      (blockLUSchurStepPivotInvNorm pivotInv)) :
    maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) ≤
      2 * blockMaxNorm hm hr A :=
  stageHistoryGrowthMatrix_le_two_of_active_stage_bound
    hN hm hr A pivotInv
    (fun k i j _hk hik hjk =>
      by
        simpa [schurStageNorm,
          block_norm_eq_maxEntryNorm hr
            (schurStageBlock A pivotInv k i j)] using
          active_stage_block_bound_of_column_bdd_diag_lower
            hm hr A pivotInv invDiagBound hDom hDiagBound hDiagLower
            k i j hik hjk)

/--
    direct one-sided-certificate route to `rho <= 2` for the finite
    function-block stage-history growth factor. -/
theorem stageHistoryGrowthFactor_le_two_of_column_bdd_diag_lower
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hDiagLower : SchurStageActivePivotInvDiagLower
      (blockLUSchurStepDiagLowerCert invDiagBound A pivotInv)
      (blockLUSchurStepPivotInvNorm pivotInv)) :
    growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
        (stageHistoryGrowthMatrix
          (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
      2 := by
  exact
    growthFactorEntry_le_of_maxEntryNorm_le_mul
      (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
      (stageHistoryGrowthMatrix
        (Nat.mul_pos hm hr) hm hr A pivotInv)
      hApos
      (by
        rw [maxEntryNorm_blockMatrixFlatFin_eq_blockMaxNorm hm hr A]
        exact
          stageHistoryGrowthMatrix_le_two_of_column_bdd_diag_lower
            (Nat.mul_pos hm hr) hm hr A pivotInv invDiagBound hDom hDiagBound
            hDiagLower)

/--
    direct one-sided-certificate package for both 's assembled
    upper-factor bound and the finite function-block `rho <= 2` consequence.

    This is the direct-certificate analogue of the source-table package:
    the remaining analytic obligation is exactly the concrete active
    one-sided pivot certificate for `diagLowerCert`, not an auxiliary table. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_diag_lower
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hDiagLower : SchurStageActivePivotInvDiagLower
      (blockLUSchurStepDiagLowerCert invDiagBound A pivotInv)
      (blockLUSchurStepPivotInvNorm pivotInv)) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
        2 :=
  ⟨upperFromStages_blockMaxNorm_bound_of_column_bdd_diag_lower
      hm hr A pivotInv invDiagBound hDom hDiagBound hDiagLower,
    stageHistoryGrowthFactor_le_two_of_column_bdd_diag_lower
      hm hr A pivotInv hApos invDiagBound hDom hDiagBound hDiagLower⟩

/-- the local result and:
    continuous-linear lower-norm source table for both the assembled
    upper-factor bound and the finite function-block `rho <= 2` consequence.

    This composes the arbitrary-norm lower-norm source-table construction with
    the direct one-sided active pivot certificate package.  The remaining
    analytic inputs are the column block diagonal dominance hypothesis, the
    initial diagonal lower table, and the two-sided active pivot inverse
    identities for the chosen continuous-linear model. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_continuousLinearMap_source_table
    {m r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (hm : 0 < m) (hr : 0 < r)
    (hunit : ({x : E | ‖x‖ = 1} : Set E).Nonempty)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (stageBlock : ℕ → Fin m → Fin m → E →L[ℝ] E)
    (pivotInvCLM : ℕ → E →L[ℝ] E)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m,
      invDiagBound j ≤ continuousLinearMapLowerNorm (stageBlock 0 j j) hunit)
    (hStageNorm : ∀ k : ℕ, ∀ i j : Fin m,
      ‖stageBlock k i j‖ = schurStageNorm A pivotInv k i j)
    (hPivotNorm : ∀ k : ℕ,
      ‖pivotInvCLM k‖ = blockLUSchurStepPivotInvNorm pivotInv k)
    (hSchur : ∀ k : ℕ, ∀ hk : k < m, ∀ j : Fin m,
      k + 1 ≤ j.val → ∀ x : E,
        stageBlock (k + 1) j j x =
          stageBlock k j j x -
            stageBlock k j ⟨k, hk⟩
              (pivotInvCLM k (stageBlock k ⟨k, hk⟩ j x)))
    (hLeft : ∀ k : ℕ, ∀ hk : k < m, ∀ x : E,
      pivotInvCLM k (stageBlock k ⟨k, hk⟩ ⟨k, hk⟩ x) = x)
    (hRight : ∀ k : ℕ, ∀ hk : k < m, ∀ y : E,
      stageBlock k ⟨k, hk⟩ ⟨k, hk⟩ (pivotInvCLM k y) = y) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
        2 := by
  have hDiagLower :
      SchurStageActivePivotInvDiagLower
        (blockLUSchurStepDiagLowerCert invDiagBound A pivotInv)
        (blockLUSchurStepPivotInvNorm pivotInv) :=
    diagLowerCert_diag_lower_of_continuousLinearMap_source_table
      hunit invDiagBound A pivotInv stageBlock pivotInvCLM
      hInit hStageNorm hPivotNorm hSchur hLeft hRight
  exact
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_diag_lower
      hm hr A pivotInv hApos invDiagBound hDom hDiagBound hDiagLower

/-- the local result and:
    determinant-nonzero form of the continuous-linear lower-norm source-table
    package for the assembled upper-factor bound and finite function-block
    `rho <= 2` consequence. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_continuousLinearMap_source_table_of_det_ne_zero
    {m r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (hm : 0 < m) (hr : 0 < r)
    (hunit : ({x : E | ‖x‖ = 1} : Set E).Nonempty)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hdet :
      Matrix.det (blockMatrixFlatFin A :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (invDiagBound : Fin m → ℝ)
    (stageBlock : ℕ → Fin m → Fin m → E →L[ℝ] E)
    (pivotInvCLM : ℕ → E →L[ℝ] E)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m,
      invDiagBound j ≤ continuousLinearMapLowerNorm (stageBlock 0 j j) hunit)
    (hStageNorm : ∀ k : ℕ, ∀ i j : Fin m,
      ‖stageBlock k i j‖ = schurStageNorm A pivotInv k i j)
    (hPivotNorm : ∀ k : ℕ,
      ‖pivotInvCLM k‖ = blockLUSchurStepPivotInvNorm pivotInv k)
    (hSchur : ∀ k : ℕ, ∀ hk : k < m, ∀ j : Fin m,
      k + 1 ≤ j.val → ∀ x : E,
        stageBlock (k + 1) j j x =
          stageBlock k j j x -
            stageBlock k j ⟨k, hk⟩
              (pivotInvCLM k (stageBlock k ⟨k, hk⟩ j x)))
    (hLeft : ∀ k : ℕ, ∀ hk : k < m, ∀ x : E,
      pivotInvCLM k (stageBlock k ⟨k, hk⟩ ⟨k, hk⟩ x) = x)
    (hRight : ∀ k : ℕ, ∀ hk : k < m, ∀ y : E,
      stageBlock k ⟨k, hk⟩ ⟨k, hk⟩ (pivotInvCLM k y) = y) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv)
          (maxEntryNorm_pos_of_det_ne_zero
            (Nat.mul_pos hm hr) (blockMatrixFlatFin A) hdet) ≤
        2 := by
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin A) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin A) hdet
  simpa [hN, hApos] using
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_continuousLinearMap_source_table
      hm hr hunit A pivotInv hApos invDiagBound stageBlock pivotInvCLM
      hDom hDiagBound hInit hStageNorm hPivotNorm hSchur hLeft hRight

/--
    finite function-block stage-history norm bound from active pivot
    right-inverse data plus the reciprocal diagonal certificate. -/
theorem
    stageHistoryGrowthMatrix_le_two_of_column_bdd_pivot_right_inverse_reciprocal
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (invDiagBound : Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageBlock A pivotInv
          k ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hReciprocal : ∀ k : ℕ, ∀ hk : k < m,
      blockLUSchurStepDiagLowerCert invDiagBound A pivotInv
          k ⟨k, hk⟩ =
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) ≤
      2 * blockMaxNorm hm hr A :=
  stageHistoryGrowthMatrix_le_two_of_active_stage_bound
    hN hm hr A pivotInv
    (fun k i j _hk hik hjk =>
      by
        simpa [schurStageNorm,
          block_norm_eq_maxEntryNorm hr
            (schurStageBlock A pivotInv k i j)] using
          active_stage_block_bound_of_column_bdd_pivot_right_inverse_reciprocal
            hm hr A pivotInv invDiagBound hDom hDiagBound
            hPivotRight hReciprocal k i j hik hjk)

/--
    finite function-block `rho <= 2` consequence from active pivot
    right-inverse data plus the reciprocal diagonal certificate. -/
theorem
    stageHistoryGrowthFactor_le_two_of_column_bdd_pivot_right_inverse_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageBlock A pivotInv
          k ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hReciprocal : ∀ k : ℕ, ∀ hk : k < m,
      blockLUSchurStepDiagLowerCert invDiagBound A pivotInv
          k ⟨k, hk⟩ =
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
        (stageHistoryGrowthMatrix
          (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
      2 := by
  exact
    growthFactorEntry_le_of_maxEntryNorm_le_mul (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
      (stageHistoryGrowthMatrix
        (Nat.mul_pos hm hr) hm hr A pivotInv)
      hApos
      (by
        rw [maxEntryNorm_blockMatrixFlatFin_eq_blockMaxNorm hm hr A]
        exact
          stageHistoryGrowthMatrix_le_two_of_column_bdd_pivot_right_inverse_reciprocal
            (Nat.mul_pos hm hr) hm hr A pivotInv invDiagBound hDom hDiagBound
            hPivotRight hReciprocal)

/--
    one package for the right-inverse/reciprocal column-BDD route, proving both
    the assembled-upper bound and the finite function-block
    `rho <= 2` consequence. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_pivot_right_inverse_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageBlock A pivotInv
          k ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hReciprocal : ∀ k : ℕ, ∀ hk : k < m,
      blockLUSchurStepDiagLowerCert invDiagBound A pivotInv
          k ⟨k, hk⟩ =
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
        2 :=
  ⟨upperFromStages_blockMaxNorm_bound_of_column_bdd_pivot_right_inverse_reciprocal
      hm hr A pivotInv invDiagBound hDom hDiagBound hPivotRight hReciprocal,
    stageHistoryGrowthFactor_le_two_of_column_bdd_pivot_right_inverse_reciprocal
      hm hr A pivotInv hApos invDiagBound hDom hDiagBound
      hPivotRight hReciprocal⟩

/--
    source-table route to the finite function-block stage-history norm bound.

    This is the norm-level companion of
    `stageHistoryGrowthFactor_le_two_of_column_bdd_source_table`.
    It keeps the source inverse-bound table as the only analytic input. -/
theorem stageHistoryGrowthMatrix_le_two_of_column_bdd_source_table
    {N m r : ℕ} (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m, invDiagBound j ≤ stageInvDiagBound 0 j)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (schurStageNorm A pivotInv)
      stageInvDiagBound
      (blockLUSchurStepPivotInvNorm pivotInv))
    (hActiveUpper : ∀ k : ℕ, ∀ hk : k < m,
      stageInvDiagBound k ⟨k, hk⟩ ≤
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    maxEntryNorm hN
        (stageHistoryGrowthMatrix hN hm hr A pivotInv) ≤
      2 * blockMaxNorm hm hr A :=
  stageHistoryGrowthMatrix_le_two_of_active_stage_bound
    hN hm hr A pivotInv
    (fun k i j _hk hik hjk =>
      by
        simpa [schurStageNorm,
          block_norm_eq_maxEntryNorm hr
            (schurStageBlock A pivotInv k i j)] using
          active_stage_block_bound_of_column_bdd_source_table
            hm hr A pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
            hInit hDiagUpdate hActiveUpper k i j hik hjk)

/-- and:
    source-table route to `ρ_n <= 2` for the finite function-block
    stage-history growth factor.

    This composes the active column-BDD source-table wrapper with
    the finite stage-history growth-factor bridge.  The source inverse-bound
    table itself remains the visible analytic obligation. -/
theorem stageHistoryGrowthFactor_le_two_of_column_bdd_source_table
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m, invDiagBound j ≤ stageInvDiagBound 0 j)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (schurStageNorm A pivotInv)
      stageInvDiagBound
      (blockLUSchurStepPivotInvNorm pivotInv))
    (hActiveUpper : ∀ k : ℕ, ∀ hk : k < m,
      stageInvDiagBound k ⟨k, hk⟩ ≤
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
        (stageHistoryGrowthMatrix
          (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
      2 :=
  stageHistoryGrowthFactor_le_two_of_active_stage_bound
    hm hr A pivotInv hApos
    (fun k i j _hk hik hjk =>
      by
        simpa [schurStageNorm,
          block_norm_eq_maxEntryNorm hr
            (schurStageBlock A pivotInv k i j)] using
          active_stage_block_bound_of_column_bdd_source_table
            hm hr A pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
            hInit hDiagUpdate hActiveUpper k i j hik hjk)

/--
    one public source-table package for both 's assembled upper-factor
    bound and the finite function-block stage-history `rho <= 2` consequence.

    This is bookkeeping only: the source inverse-bound table and active
    reciprocal upper bounds remain the mathematical source obligation. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m, invDiagBound j ≤ stageInvDiagBound 0 j)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (schurStageNorm A pivotInv)
      stageInvDiagBound
      (blockLUSchurStepPivotInvNorm pivotInv))
    (hActiveUpper : ∀ k : ℕ, ∀ hk : k < m,
      stageInvDiagBound k ⟨k, hk⟩ ≤
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
        2 :=
  ⟨upperFromStages_blockMaxNorm_bound_of_column_bdd_source_table
      hm hr A pivotInv invDiagBound stageInvDiagBound hDom hDiagBound
      hInit hDiagUpdate hActiveUpper,
    stageHistoryGrowthFactor_le_two_of_column_bdd_source_table
      hm hr A pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
      hInit hDiagUpdate hActiveUpper⟩

/--
    reciprocal-equality source-table package for 's assembled
    upper-factor bound and the finite function-block `rho <= 2` consequence.

    The source proof naturally identifies the active source-table entries with
    reciprocal pivot-inverse norms.  This wrapper uses that equality to
    discharge the one-sided active-upper premise of the general source-table
    package; proving the table and its update remains open. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m, invDiagBound j ≤ stageInvDiagBound 0 j)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (schurStageNorm A pivotInv)
      stageInvDiagBound
      (blockLUSchurStepPivotInvNorm pivotInv))
    (hReciprocal : SchurStageActivePivotInvReciprocal
      stageInvDiagBound (blockLUSchurStepPivotInvNorm pivotInv)) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
        2 :=
  upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table
    hm hr A pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
    hInit hDiagUpdate
    (fun k hk => by
      rw [hReciprocal k hk])

/--
    determinant-nonzero reciprocal source-table package for and the
    finite function-block `rho <= 2` consequence.

    This is the reciprocal-table analogue of
    `upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_det_ne_zero`:
    it derives the positive growth-factor denominator from
    `det (blockMatrixFlatFin A) != 0`, while the source inverse-bound table and
    its diagonal-update data remain explicit. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_reciprocal_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin A :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m, invDiagBound j ≤ stageInvDiagBound 0 j)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (schurStageNorm A pivotInv)
      stageInvDiagBound
      (blockLUSchurStepPivotInvNorm pivotInv))
    (hReciprocal : SchurStageActivePivotInvReciprocal
      stageInvDiagBound (blockLUSchurStepPivotInvNorm pivotInv)) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv)
          (maxEntryNorm_pos_of_det_ne_zero
            (Nat.mul_pos hm hr) (blockMatrixFlatFin A) hdet) ≤
        2 := by
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin A) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin A) hdet
  simpa [hN, hApos] using
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_reciprocal
      hm hr A pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
      hInit hDiagUpdate hReciprocal

/--
    determinant-nonzero source-table package for and the finite
    function-block `rho <= 2` consequence.

    This is the source-table package with the growth-factor denominator
    positivity derived from `det(blockMatrixFlatFin A) != 0`; the source
    inverse-bound table and active reciprocal upper bounds remain explicit. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin A :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInit : ∀ j : Fin m, invDiagBound j ≤ stageInvDiagBound 0 j)
    (hDiagUpdate : SchurStageActiveDiagLowerUpdate
      (schurStageNorm A pivotInv)
      stageInvDiagBound
      (blockLUSchurStepPivotInvNorm pivotInv))
    (hActiveUpper : ∀ k : ℕ, ∀ hk : k < m,
      stageInvDiagBound k ⟨k, hk⟩ ≤
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv)
          (maxEntryNorm_pos_of_det_ne_zero
            (Nat.mul_pos hm hr) (blockMatrixFlatFin A) hdet) ≤
        2 := by
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin A) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin A) hdet
  simpa [hN, hApos] using
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table
      hm hr A pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
      hInit hDiagUpdate hActiveUpper

/--
    exact diagonal-update equality form of the paired source-table package.

    This is a source-facing convenience wrapper over
    `upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table`:
    the initial table is given by equality and the active update is given by
    the displayed recurrence, while the active reciprocal upper bounds remain
    the analytic source obligation. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_diag_eq
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInitEq : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hDiagEq : ∀ k : ℕ, ∀ hk : k < m, ∀ j : Fin m,
      k + 1 ≤ j.val →
        stageInvDiagBound (k + 1) j =
          stageInvDiagBound k j -
            schurStageNorm A pivotInv k j ⟨k, hk⟩ *
              blockLUSchurStepPivotInvNorm pivotInv k *
              schurStageNorm A pivotInv k ⟨k, hk⟩ j)
    (hActiveUpper : ∀ k : ℕ, ∀ hk : k < m,
      stageInvDiagBound k ⟨k, hk⟩ ≤
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
        2 :=
  upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table
    hm hr A pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
    (by
      intro j
      rw [hInitEq j])
    (active_diag_lower_update_of_eq
      A pivotInv stageInvDiagBound hDiagEq)
    hActiveUpper

/--
    determinant-nonzero exact diagonal-update equality form of the paired
    source-table package.

    This removes the separate positive growth-factor denominator hypothesis
    from the exact-update wrapper; the source inverse-bound table data and
    active reciprocal upper bounds remain explicit. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_diag_eq_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin A :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInitEq : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hDiagEq : ∀ k : ℕ, ∀ hk : k < m, ∀ j : Fin m,
      k + 1 ≤ j.val →
        stageInvDiagBound (k + 1) j =
          stageInvDiagBound k j -
            schurStageNorm A pivotInv k j ⟨k, hk⟩ *
              blockLUSchurStepPivotInvNorm pivotInv k *
              schurStageNorm A pivotInv k ⟨k, hk⟩ j)
    (hActiveUpper : ∀ k : ℕ, ∀ hk : k < m,
      stageInvDiagBound k ⟨k, hk⟩ ≤
        (blockLUSchurStepPivotInvNorm pivotInv k)⁻¹) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv)
          (maxEntryNorm_pos_of_det_ne_zero
            (Nat.mul_pos hm hr) (blockMatrixFlatFin A) hdet) ≤
        2 :=
  upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_det_ne_zero
    hm hr A pivotInv invDiagBound stageInvDiagBound hdet hDom hDiagBound
    (by
      intro j
      rw [hInitEq j])
    (active_diag_lower_update_of_eq
      A pivotInv stageInvDiagBound hDiagEq)
    hActiveUpper

/--
    exact diagonal-update equality plus reciprocal source-table form of the
    paired /finite-history package.

    This is the statement-shaped source-table surface: the initial source table and
    the active recurrence are given by equality, and the active pivot
    entries are reciprocal pivot-inverse norms.  The construction of that
    source table remains the open analytic step. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_diag_eq_reciprocal
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (hApos : 0 < maxEntryNorm (Nat.mul_pos hm hr) (blockMatrixFlatFin A))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInitEq : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hDiagEq : ∀ k : ℕ, ∀ hk : k < m, ∀ j : Fin m,
      k + 1 ≤ j.val →
        stageInvDiagBound (k + 1) j =
          stageInvDiagBound k j -
            schurStageNorm A pivotInv k j ⟨k, hk⟩ *
              blockLUSchurStepPivotInvNorm pivotInv k *
              schurStageNorm A pivotInv k ⟨k, hk⟩ j)
    (hReciprocal : SchurStageActivePivotInvReciprocal
      stageInvDiagBound (blockLUSchurStepPivotInvNorm pivotInv)) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv) hApos ≤
        2 :=
  upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_reciprocal
    hm hr A pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
    (by
      intro j
      rw [hInitEq j])
    (active_diag_lower_update_of_eq
      A pivotInv stageInvDiagBound hDiagEq)
    hReciprocal

/--
    determinant-nonzero exact-update reciprocal source-table package.

    This combines the statement-shaped exact-update/reciprocal source-table surface
    with determinant-derived positivity for the growth-factor denominator. -/
theorem
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_diag_eq_reciprocal_of_det_ne_zero
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → (Fin r → Fin r → ℝ))
    (pivotInv : ℕ → (Fin r → Fin r → ℝ))
    (invDiagBound : Fin m → ℝ)
    (stageInvDiagBound : ℕ → Fin m → ℝ)
    (hdet :
      Matrix.det (blockMatrixFlatFin A :
        Matrix (Fin (m * r)) (Fin (m * r)) ℝ) ≠ 0)
    (hDom : IsBlockDiagDomCol m
      (fun i j : Fin m => maxEntryNorm hr (A i j)) invDiagBound)
    (hDiagBound : ∀ j : Fin m,
      invDiagBound j ≤ maxEntryNorm hr (A j j))
    (hInitEq : ∀ j : Fin m, stageInvDiagBound 0 j = invDiagBound j)
    (hDiagEq : ∀ k : ℕ, ∀ hk : k < m, ∀ j : Fin m,
      k + 1 ≤ j.val →
        stageInvDiagBound (k + 1) j =
          stageInvDiagBound k j -
            schurStageNorm A pivotInv k j ⟨k, hk⟩ *
              blockLUSchurStepPivotInvNorm pivotInv k *
              schurStageNorm A pivotInv k ⟨k, hk⟩ j)
    (hReciprocal : SchurStageActivePivotInvReciprocal
      stageInvDiagBound (blockLUSchurStepPivotInvNorm pivotInv)) :
    blockMaxNorm hm hr (upperFromStages A pivotInv) ≤
        2 * blockMaxNorm hm hr A ∧
      growthFactorEntry (Nat.mul_pos hm hr) (blockMatrixFlatFin A)
          (stageHistoryGrowthMatrix
            (Nat.mul_pos hm hr) hm hr A pivotInv)
          (maxEntryNorm_pos_of_det_ne_zero
            (Nat.mul_pos hm hr) (blockMatrixFlatFin A) hdet) ≤
        2 := by
  let hN : 0 < m * r := Nat.mul_pos hm hr
  let hApos : 0 < maxEntryNorm hN (blockMatrixFlatFin A) :=
    maxEntryNorm_pos_of_det_ne_zero hN (blockMatrixFlatFin A) hdet
  simpa [hN, hApos] using
    upperFromStages_and_stageHistoryGrowthFactor_le_two_of_column_bdd_source_table_of_diag_eq_reciprocal
      hm hr A pivotInv hApos invDiagBound stageInvDiagBound hDom hDiagBound
      hInitEq hDiagEq hReciprocal

end NumStability
