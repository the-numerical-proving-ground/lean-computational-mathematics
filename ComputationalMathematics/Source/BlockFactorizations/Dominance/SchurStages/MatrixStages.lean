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
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.BlockMatrices
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.DiagonalDominance
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.Factorization
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.RecursiveFactorization
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.SchurComplement
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseMaximum
import ComputationalMathematics.Source.BlockFactorizations.LU.ExplicitOneStep
import ComputationalMathematics.Source.BlockFactorizations.Dominance.NormAndSchurBounds.SchurStageAnalysis
import ComputationalMathematics.Source.BlockFactorizations.LU.LeadingBlocks.Factorization
import ComputationalMathematics.Source.BlockFactorizations.Dominance.PivotExistence.PivotExistence

/-!
# Matrix Stages

This module formalizes the statements for
`.MatrixStages`.
-/

namespace NumStability

open scoped BigOperators
open scoped Matrix
open Filter Asymptotics


/-- Upper block factor assembled from the matrix-product
    Schur stages. -/
noncomputable def upperFromMatrixStages {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
  fun i j =>
    if i.val ≤ j.val then
      schurStageMatrixBlock A pivotInv i.val i j
    else 0

/-- Lower block factor assembled from the matrix-product
    Schur stages.

    The diagonal blocks are identities.  Below the diagonal, the block in
    column `j` is the stage-`j` multiplier `Aᵢⱼ^(j) Aⱼⱼ^(j)⁻¹`, represented by
    the supplied `pivotInv j`.  Above the diagonal the factor is zero. -/
noncomputable def lowerFromMatrixStages {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
  fun i j =>
    if j.val < i.val then
      schurStageMatrixBlock A pivotInv j.val i j *
        pivotInv j.val
    else if i = j then idBlock r else zeroBlock r

/-- On or above the block diagonal, the assembled matrix-stage upper factor is
    exactly the block stored at the corresponding stage. -/
theorem upperFromMatrixStages_eq_of_le {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {i j : Fin m} (hij : i.val ≤ j.val) :
    upperFromMatrixStages A pivotInv i j =
      schurStageMatrixBlock A pivotInv i.val i j := by
  simp [upperFromMatrixStages, hij]

/-- Below the block diagonal, the assembled matrix-stage upper factor is zero. -/
theorem upperFromMatrixStages_lower_zero {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {i j : Fin m} (hji : j.val < i.val) :
    upperFromMatrixStages A pivotInv i j = zeroBlock r := by
  have hnot : ¬ i.val ≤ j.val := Nat.not_le.mpr hji
  ext s t
  simp [upperFromMatrixStages, hnot, zeroBlock]

/-- In the assembled matrix-stage upper factor, the first block row is the
    first block row of the input matrix. -/
theorem upperFromMatrixStages_first_row {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (j : Fin (m + 1)) :
    upperFromMatrixStages A pivotInv 0 j = A 0 j := by
  simp [upperFromMatrixStages,
    schurStageMatrixBlock,
    schurStageBlock]

/-- Strictly below the block diagonal, the assembled matrix-stage lower factor
    is the stage multiplier `Aᵢⱼ^(j) Aⱼⱼ^(j)⁻¹`. -/
theorem lowerFromMatrixStages_eq_of_lt {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {i j : Fin m} (hji : j.val < i.val) :
    lowerFromMatrixStages A pivotInv i j =
      schurStageMatrixBlock A pivotInv j.val i j *
        pivotInv j.val := by
  simp [lowerFromMatrixStages, hji]

/-- The assembled matrix-stage lower factor has identity diagonal blocks. -/
theorem lowerFromMatrixStages_diag {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (i : Fin m) :
    lowerFromMatrixStages A pivotInv i i = idBlock r := by
  simp [lowerFromMatrixStages]

/-- Above the block diagonal, the assembled matrix-stage lower factor is zero. -/
theorem lowerFromMatrixStages_upper_zero {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {i j : Fin m} (hij : i.val < j.val) :
    lowerFromMatrixStages A pivotInv i j = zeroBlock r := by
  have hnot : ¬ j.val < i.val := Nat.not_lt.mpr (Nat.le_of_lt hij)
  have hne : i ≠ j := by
    intro hEq
    subst j
    exact Nat.lt_irrefl i.val hij
  ext s t
  simp [lowerFromMatrixStages, hnot, hne, zeroBlock]

/-- In the assembled matrix-stage lower factor, the first block column below
    the diagonal is the first pivot multiplier `Aᵢ₀^(0) pivotInv 0`. -/
theorem lowerFromMatrixStages_first_column {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {i : Fin (m + 1)} (hi : 0 < i.val) :
    lowerFromMatrixStages A pivotInv i 0 =
      A i 0 * pivotInv 0 := by
  simp [lowerFromMatrixStages, hi,
    schurStageMatrixBlock,
    schurStageBlock]

/-- The assembled matrix-stage upper factor is the one-step upper factor whose
    trailing block is assembled from the shifted Schur-tail stage table. -/
theorem upperFromMatrixStages_succ_eq_blockLUOneStepU
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    upperFromMatrixStages A pivotInv =
      blockLUOneStepU A
        (upperFromMatrixStages
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1))) := by
  ext i j s t
  by_cases hi : i = 0
  · subst i
    simp [blockLUOneStepU,
      upperFromMatrixStages_first_row]
  · by_cases hj : j = 0
    · subst j
      have hji : (0 : Fin (m + 1)).val < i.val := by
        have hival : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simpa using Nat.pos_of_ne_zero hival
      simp [blockLUOneStepU, hi,
        upperFromMatrixStages_lower_zero A pivotInv hji,
        zeroBlock]
    · have hpred_le_iff :
          (i.pred hi).val ≤ (j.pred hj).val ↔ i.val ≤ j.val := by
        rw [Fin.val_pred, Fin.val_pred]
        have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        have hj0 : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        omega
      by_cases hij : i.val ≤ j.val
      · have htail :=
          schurStageMatrixBlock_tail_shift A pivotInv
            (i.pred hi).val (i.pred hi) (j.pred hj)
        have hidx : Fin.succ (i.pred hi) = i := Fin.succ_pred i hi
        have hstage :
            schurStageMatrixBlock
                (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1))
                (i.pred hi).val (i.pred hi) (j.pred hj) =
              schurStageMatrixBlock A pivotInv i.val i j := by
          have hi_pos : 0 < i.val :=
            Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          have hval : i.val - 1 + 1 = i.val :=
            Nat.sub_add_cancel hi_pos
          simpa [hidx, Fin.val_pred, hval] using htail
        have hpred_le : (i.pred hi).val ≤ (j.pred hj).val :=
          hpred_le_iff.mpr hij
        have hcond : i.val ≤ j.val - 1 + 1 := by
          have hjpos : 0 < j.val :=
            Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
          have hsub : j.val - 1 + 1 = j.val :=
            Nat.sub_add_cancel hjpos
          simpa [hsub] using hij
        simpa [blockLUOneStepU, hi, hj,
          upperFromMatrixStages, hij, hcond, Fin.val_pred]
          using congr_fun (congr_fun hstage.symm s) t
      · have hcond : ¬ i.val ≤ j.val - 1 + 1 := by
          have hjpos : 0 < j.val :=
            Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
          have hsub : j.val - 1 + 1 = j.val :=
            Nat.sub_add_cancel hjpos
          simpa [hsub] using hij
        simp [blockLUOneStepU, hi, hj,
          upperFromMatrixStages, hij, hcond]

/-- The assembled matrix-stage lower factor is the one-step lower factor whose
    trailing block is assembled from the shifted Schur-tail stage table. -/
theorem lowerFromMatrixStages_succ_eq_blockLUOneStepL
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    lowerFromMatrixStages A pivotInv =
      blockLUOneStepL A (pivotInv 0)
        (lowerFromMatrixStages
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1))) := by
  ext i j s t
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [blockLUOneStepL, lowerFromMatrixStages]
    · have h0ne : (0 : Fin (m + 1)) ≠ j := by
        intro h
        exact hj h.symm
      simp [blockLUOneStepL,
        lowerFromMatrixStages, hj, h0ne, zeroBlock]
  · by_cases hj : j = 0
    · subst j
      have hi_pos : 0 < i.val :=
        Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      simpa [blockLUOneStepL, hi, Matrix.mul_apply] using
        congr_fun
          (congr_fun
            (lowerFromMatrixStages_first_column
              A pivotInv hi_pos) s) t
    · have hpred_lt_iff :
          (j.pred hj).val < (i.pred hi).val ↔ j.val < i.val := by
        rw [Fin.val_pred, Fin.val_pred]
        have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        have hj0 : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        omega
      by_cases hji : j.val < i.val
      · have htail :=
          schurStageMatrixBlock_tail_shift A pivotInv
            (j.pred hj).val (i.pred hi) (j.pred hj)
        have hiidx : Fin.succ (i.pred hi) = i := Fin.succ_pred i hi
        have hjidx : Fin.succ (j.pred hj) = j := Fin.succ_pred j hj
        have hj_pos : 0 < j.val :=
          Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        have hjval : j.val - 1 + 1 = j.val :=
          Nat.sub_add_cancel hj_pos
        have hstage :
            schurStageMatrixBlock
                (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1))
                (j.pred hj).val (i.pred hi) (j.pred hj) =
              schurStageMatrixBlock A pivotInv j.val i j := by
          simpa [hiidx, hjidx, Fin.val_pred, hjval] using htail
        have hpred_lt : (j.pred hj).val < (i.pred hi).val :=
          hpred_lt_iff.mpr hji
        have hcond : j.val - 1 < i.val - 1 := by
          simpa [Fin.val_pred] using hpred_lt
        have hprod :
            schurStageMatrixBlock
                (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1))
                (j.pred hj).val (i.pred hi) (j.pred hj) * pivotInv j.val =
              schurStageMatrixBlock A pivotInv j.val i j *
                pivotInv j.val := by
          exact congrArg (fun B => B * pivotInv j.val) hstage
        simpa [blockLUOneStepL, hi, hj,
          lowerFromMatrixStages, hji, hcond,
          Fin.val_pred, hjval]
          using congr_fun (congr_fun hprod.symm s) t
      · by_cases heq : i = j
        · subst j
          simp [blockLUOneStepL, hi, lowerFromMatrixStages]
        · have hpred_not : ¬ (j.pred hj).val < (i.pred hi).val := by
            exact fun h => hji (hpred_lt_iff.mp h)
          have hpred_ne : i.pred hi ≠ j.pred hj := by
            intro h
            apply heq
            calc
              i = Fin.succ (i.pred hi) := (Fin.succ_pred i hi).symm
              _ = Fin.succ (j.pred hj) := by rw [h]
              _ = j := Fin.succ_pred j hj
          have hcond : ¬ j.val - 1 < i.val - 1 := by
            simpa [Fin.val_pred] using hpred_not
          simp [blockLUOneStepL, hi, hj,
            lowerFromMatrixStages, hji, heq,
            hcond, hpred_ne, zeroBlock]

/--
    the assembled matrix-product stage factors satisfy the block-LU
    specification when every recorded pivot inverse is a left inverse of the
    corresponding active pivot block. -/
theorem matrixStages_blockLUFactSpec_of_pivot_left_inverse
    {r : ℕ} :
    ∀ {m : ℕ}
      (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
      (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ),
      (∀ k : ℕ, ∀ hk : k < m,
        IsLeftInverse r
          (schurStageMatrixBlock A pivotInv k
            ⟨k, hk⟩ ⟨k, hk⟩)
          (pivotInv k)) →
      BlockLUFactSpec m r A
        (lowerFromMatrixStages A pivotInv)
        (upperFromMatrixStages A pivotInv) := by
  intro m
  induction m with
  | zero =>
      intro A pivotInv hPivot
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ m ih =>
      intro A pivotInv hPivot
      let S : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
        blockSchur A (pivotInv 0)
      let shiftedPivot : ℕ → Matrix (Fin r) (Fin r) ℝ :=
        fun q => pivotInv (q + 1)
      have hInvLeft : ∀ s t : Fin r,
          ∑ l : Fin r, pivotInv 0 s l * A 0 0 l t = if s = t then 1 else 0 := by
        intro s t
        have h0 := hPivot 0 (Nat.succ_pos m)
        exact h0 s t
      have hTailPivot : ∀ k : ℕ, ∀ hk : k < m,
          IsLeftInverse r
            (schurStageMatrixBlock S shiftedPivot k
              ⟨k, hk⟩ ⟨k, hk⟩)
            (shiftedPivot k) := by
        intro k hk s t
        have hkFull : k + 1 < m + 1 := Nat.succ_lt_succ hk
        have hshift :=
          schurStageMatrixBlock_tail_shift
            A pivotInv k ⟨k, hk⟩ ⟨k, hk⟩
        have hpivot :
            (Fin.succ (⟨k, hk⟩ : Fin m) : Fin (m + 1)) =
              ⟨k + 1, hkFull⟩ := by
          ext
          rfl
        dsimp [S, shiftedPivot]
        rw [hshift, hpivot]
        exact hPivot (k + 1) hkFull s t
      have hTailFact :
          BlockLUFactSpec m r S
            (lowerFromMatrixStages S shiftedPivot)
            (upperFromMatrixStages S shiftedPivot) :=
        ih S shiftedPivot hTailPivot
      have hOne :
          BlockLUFactSpec (m + 1) r A
            (blockLUOneStepL A (pivotInv 0)
              (lowerFromMatrixStages S shiftedPivot))
            (blockLUOneStepU A
              (upperFromMatrixStages S shiftedPivot)) := by
        exact block_lu_one_step_explicit A (pivotInv 0) hInvLeft
          (lowerFromMatrixStages S shiftedPivot)
          (upperFromMatrixStages S shiftedPivot)
          hTailFact
      rw [lowerFromMatrixStages_succ_eq_blockLUOneStepL
          A pivotInv,
        upperFromMatrixStages_succ_eq_blockLUOneStepU
          A pivotInv]
      simpa [S, shiftedPivot] using hOne

/-- Product-entry form of
    `matrixStages_blockLUFactSpec_of_pivot_left_inverse`.
    This is the source reconstruction equality for the assembled
    matrix-stage factors, under the explicit pivot-left-inverse certificate. -/
theorem matrixStages_product_eq_of_pivot_left_inverse
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotLeft : ∀ k : ℕ, ∀ hk : k < m,
      IsLeftInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k)) :
    ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages A pivotInv i k s l *
          upperFromMatrixStages A pivotInv k j l t =
        A i j s t := by
  exact
    (matrixStages_blockLUFactSpec_of_pivot_left_inverse
      A pivotInv hPivotLeft).product_eq

/-- proof step:
    at stage zero, the active pivot is the original first
    diagonal block, so the BDD all-prefix inverse table supplies its canonical
    two-sided inverse. -/
theorem
    initial_pivot_nonsingInv_isInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin m → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol m (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin m, invDiagBound j ≤ 0) :
    IsInverse r
      (schurStageMatrixBlock A pivotInv 0
        ⟨0, hm⟩ ⟨0, hm⟩)
      (nonsingInv r
        (schurStageMatrixBlock A pivotInv 0
          ⟨0, hm⟩ ⟨0, hm⟩)) := by
  have hDiag :=
    diag_nonsingInv_isInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      A invDiagBound hPrefix hDom hBound ⟨0, hm⟩
  simpa [schurStageMatrixBlock,
    schurStageBlock] using hDiag

/-- proof step:
    right-inverse projection of the BDD stage-zero canonical pivot inverse. -/
theorem
    initial_pivot_nonsingInv_isRightInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin m → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol m (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin m, invDiagBound j ≤ 0) :
    IsRightInverse r
      (schurStageMatrixBlock A pivotInv 0
        ⟨0, hm⟩ ⟨0, hm⟩)
      (nonsingInv r
        (schurStageMatrixBlock A pivotInv 0
          ⟨0, hm⟩ ⟨0, hm⟩)) :=
  (initial_pivot_nonsingInv_isInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    hm A pivotInv invDiagBound hPrefix hDom hBound).2

/-- proof step:
    determinant nonsingularity of the stage-zero pivot forced by
    the all-leading-prefix BDD table. -/
theorem
    initial_pivot_det_ne_zero_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin m → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol m (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin m, invDiagBound j ≤ 0) :
    Matrix.det
      (schurStageMatrixBlock A pivotInv 0
        ⟨0, hm⟩ ⟨0, hm⟩) ≠ 0 := by
  have hRight :=
    initial_pivot_nonsingInv_isRightInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      hm A pivotInv invDiagBound hPrefix hDom hBound
  exact
    Matrix.det_ne_zero_of_right_inverse
      (A := schurStageMatrixBlock A pivotInv 0
        ⟨0, hm⟩ ⟨0, hm⟩)
      (B := nonsingInv r
        (schurStageMatrixBlock A pivotInv 0
          ⟨0, hm⟩ ⟨0, hm⟩))
      (by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact hRight i j)

/-- proof step:
    if 's supplied first pivot inverse is the canonical inverse
    forced by the BDD all-prefix table, then the first active pivot has the
    exact right-inverse certificate required by downstream pivot APIs. -/
theorem
    initial_pivot_right_inverse_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin m → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol m (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin m, invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 = nonsingInv r (A ⟨0, hm⟩ ⟨0, hm⟩)) :
    IsRightInverse r
      (schurStageMatrixBlock A pivotInv 0
        ⟨0, hm⟩ ⟨0, hm⟩)
      (pivotInv 0) := by
  have hRight :=
    initial_pivot_nonsingInv_isRightInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      hm A pivotInv invDiagBound hPrefix hDom hBound
  simpa [hPivot0, schurStageMatrixBlock,
    schurStageBlock] using hRight

/-- proof step:
    if the supplied first pivot inverse is the BDD-forced canonical inverse,
    then it is also Mathlib's `⅟` inverse for the first-split pivot block.

    This bridges the BDD `nonsingInv` route to active-suffix APIs that state
    pivot identities using `⅟(blockMatrixFirstSplitA11 ...)`. -/
theorem
    initial_pivot_eq_invOf_blockMatrixFirstSplitA11_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin (m + 1) → ℝ)
    [Invertible (blockMatrixFirstSplitA11 A)]
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol (m + 1) (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin (m + 1), invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 = nonsingInv r (A 0 0)) :
    pivotInv 0 = ⅟(blockMatrixFirstSplitA11 A) := by
  have hRightStage :=
    initial_pivot_right_inverse_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      (Nat.succ_pos m) A pivotInv invDiagBound hPrefix hDom hBound hPivot0
  have hRight :
      IsRightInverse r (blockMatrixFirstSplitA11 A) (pivotInv 0) := by
    simpa [blockMatrixFirstSplitA11, schurStageMatrixBlock,
      schurStageBlock] using hRightStage
  symm
  change (⅟(blockMatrixFirstSplitA11 A) : Matrix (Fin r) (Fin r) ℝ) =
    (pivotInv 0 : Matrix (Fin r) (Fin r) ℝ)
  apply invOf_eq_right_inv
  ext i j
  simpa [Matrix.mul_apply] using! hRight i j

/-- proof step:
    the first Schur tail in is block-nonsingular when the
    original matrix has all nonsingular leading prefixes and the first pivot
    inverse is the BDD-forced canonical inverse of the first diagonal block.

    This is the first recursive nonsingularity handoff after the stage-zero
    pivot bridge.  It does not assert the later active Schur-stage BDD
    reciprocal/source table. -/
theorem
    first_schur_tail_blockMatrixNonsingular_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))) :
    BlockMatrixNonsingular (blockSchur A (pivotInv 0)) := by
  have hDiagInv :
      IsInverse r
        (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))
        (nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))) :=
    diag_nonsingInv_isInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      A invDiagBound hPrefix hDom hBound (0 : Fin ((m + 1) + 1))
  have hInvLeft :
      ∀ s t : Fin r,
        ∑ l : Fin r,
          pivotInv 0 s l *
            A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)) l t =
          if s = t then 1 else 0 := by
    simpa [hPivot0] using! hDiagInv.1
  have hInvRight :
      ∀ s t : Fin r,
        ∑ l : Fin r,
          A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)) s l *
            pivotInv 0 l t =
          if s = t then 1 else 0 := by
    simpa [hPivot0] using! hDiagInv.2
  have hFull : BlockMatrixNonsingular A := by
    simpa [leadingBlockPrefix] using!
      hPrefix (m + 1) (Nat.lt_succ_self (m + 1))
  exact
    blockSchur_nonsingular_of_nonsingular_of_first_block_inverse
      hInvLeft hInvRight hFull

/-- proof step:
    the all-leading-prefix nonsingularity table transfers to the first
     Schur tail once the BDD-forced canonical first pivot inverse
    is used.

    This is the recursive leading-principal-block handoff needed before the
    BDD route can be iterated on Schur tails. -/
theorem
    first_schur_tail_leadingPrincipalBlockNonsingular_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))) :
    LeadingPrincipalBlockNonsingular (blockSchur A (pivotInv 0)) := by
  have hDiagInv :
      IsInverse r
        (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))
        (nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))) :=
    diag_nonsingInv_isInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      A invDiagBound hPrefix hDom hBound (0 : Fin ((m + 1) + 1))
  have hInvLeft :
      ∀ s t : Fin r,
        ∑ l : Fin r,
          pivotInv 0 s l *
            A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)) l t =
          if s = t then 1 else 0 := by
    simpa [hPivot0] using! hDiagInv.1
  have hInvRight :
      ∀ s t : Fin r,
        ∑ l : Fin r,
          A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)) s l *
            pivotInv 0 l t =
          if s = t then 1 else 0 := by
    simpa [hPivot0] using! hDiagInv.2
  have hLead : LeadingPrincipalBlockNonsingular A := by
    intro p hp
    exact hPrefix p (Nat.lt_trans (Nat.lt_succ_self p) hp)
  exact LeadingPrincipalBlockNonsingular.schur hInvLeft hInvRight hLead

/-- proof step:
    all leading prefixes of the first Schur tail are
    nonsingular under the BDD-derived canonical first pivot.

    This packages the preceding full-tail and leading-principal handoffs in
    the exact table shape consumed by the all-prefix BDD diagonal-inverse
    theorem. -/
theorem
    first_schur_tail_all_leadingBlockPrefixes_nonsingular_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))) :
    ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular
        (leadingBlockPrefix (blockSchur A (pivotInv 0)) p hp) := by
  intro p hp
  by_cases hpLead : p + 1 < m + 1
  · have hLeadTail :=
      first_schur_tail_leadingPrincipalBlockNonsingular_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
        A pivotInv invDiagBound hPrefix hDom hBound hPivot0
    simpa [leadingBlockPrefix] using hLeadTail p hpLead
  · have hpSuccLe : p + 1 ≤ m + 1 := Nat.succ_le_of_lt hp
    have hmSuccLe : m + 1 ≤ p + 1 := Nat.le_of_not_gt hpLead
    have hpSuccEq : p + 1 = m + 1 := le_antisymm hpSuccLe hmSuccLe
    have hpEq : p = m := Nat.succ.inj hpSuccEq
    subst p
    have hTail :=
      first_schur_tail_blockMatrixNonsingular_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
        A pivotInv invDiagBound hPrefix hDom hBound hPivot0
    simpa [leadingBlockPrefix] using! hTail

/-- proof step:
    tail-level canonical diagonal inverse table for the first
    Schur complement.

    Once the first Schur tail has its own column-BDD lower-bound table, the
    preceding all-prefix handoff lets the existing BDD diagonal-inverse theorem
    produce canonical `nonsingInv` two-sided inverses for every tail diagonal
    block.  This is a recursive dependency; it does not prove the tail BDD
    table itself. -/
theorem
    first_schur_tail_diag_nonsingInv_isInverse_of_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0)
    (j : Fin (m + 1)) :
    IsInverse r
      ((blockSchur A (pivotInv 0)) j j)
      (nonsingInv r ((blockSchur A (pivotInv 0)) j j)) := by
  exact
    diag_nonsingInv_isInverse_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      (blockSchur A (pivotInv 0)) tailInvDiagBound
      (first_schur_tail_all_leadingBlockPrefixes_nonsingular_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
        A pivotInv invDiagBound hPrefix hDom hBound hPivot0)
      hTailDom hTailBound j

/-- proof step:
    right-inverse projection of the first-Schur-tail canonical diagonal
    inverse table. -/
theorem
    first_schur_tail_diag_nonsingInv_isRightInverse_of_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0)
    (j : Fin (m + 1)) :
    IsRightInverse r
      ((blockSchur A (pivotInv 0)) j j)
      (nonsingInv r ((blockSchur A (pivotInv 0)) j j)) :=
  (first_schur_tail_diag_nonsingInv_isInverse_of_tail_blockDiagDomCol_diagBound_nonpos
    A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
    hTailDom hTailBound j).2

/-- proof step:
    determinant form of the first-Schur-tail diagonal inverse table. -/
theorem
    first_schur_tail_diag_det_ne_zero_of_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0)
    (j : Fin (m + 1)) :
    Matrix.det ((blockSchur A (pivotInv 0)) j j) ≠ 0 := by
  have hRight :=
    first_schur_tail_diag_nonsingInv_isRightInverse_of_tail_blockDiagDomCol_diagBound_nonpos
      A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
      hTailDom hTailBound j
  exact
    Matrix.det_ne_zero_of_right_inverse
      (A := (blockSchur A (pivotInv 0)) j j)
      (B := nonsingInv r ((blockSchur A (pivotInv 0)) j j))
      (by
        ext s t
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact hRight s t)

/--
    the stage-1 active pivot of the original matrix is the first diagonal
    block of the first Schur tail. -/
theorem stage1_pivot_eq_first_schur_tail_diag
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    schurStageMatrixBlock A pivotInv 1
        (1 : Fin ((m + 1) + 1))
        (1 : Fin ((m + 1) + 1)) =
      (blockSchur A (pivotInv 0))
        (0 : Fin (m + 1)) (0 : Fin (m + 1)) := by
  let z : Fin (m + 1) := 0
  have hsucc :
      (Fin.succ z : Fin ((m + 1) + 1)) =
        (1 : Fin ((m + 1) + 1)) := by
    ext
    rfl
  have hshift :=
    schurStageMatrixBlock_tail_shift
      A pivotInv 0 z z
  simpa [z, hsucc, schurStageMatrixBlock,
    schurStageBlock] using hshift.symm

/-- proof step:
    canonical inverse certificate for the stage-1 pivot from a
    BDD table on the first Schur tail. -/
theorem
    stage1_pivot_nonsingInv_isInverse_of_first_schur_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0) :
    IsInverse r
      (schurStageMatrixBlock A pivotInv 1
        (1 : Fin ((m + 1) + 1))
        (1 : Fin ((m + 1) + 1)))
      (nonsingInv r
        (schurStageMatrixBlock A pivotInv 1
          (1 : Fin ((m + 1) + 1))
          (1 : Fin ((m + 1) + 1)))) := by
  have hstage :=
    stage1_pivot_eq_first_schur_tail_diag A pivotInv
  have hTail :=
    first_schur_tail_diag_nonsingInv_isInverse_of_tail_blockDiagDomCol_diagBound_nonpos
      A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
      hTailDom hTailBound (0 : Fin (m + 1))
  rw [hstage]
  simpa using hTail

/-- proof step:
    if the supplied stage-1 pivot inverse is the canonical inverse of the
    first Schur-tail diagonal block, then it is a right inverse of the actual
     stage-1 pivot. -/
theorem
    stage1_pivot_right_inverse_of_pivotInv_eq_nonsingInv_first_schur_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0)
    (hPivot1 :
      pivotInv 1 =
        nonsingInv r
          ((blockSchur A (pivotInv 0))
            (0 : Fin (m + 1)) (0 : Fin (m + 1)))) :
    IsRightInverse r
      (schurStageMatrixBlock A pivotInv 1
        (1 : Fin ((m + 1) + 1))
        (1 : Fin ((m + 1) + 1)))
      (pivotInv 1) := by
  have hstage :=
    stage1_pivot_eq_first_schur_tail_diag A pivotInv
  have hTail :=
    first_schur_tail_diag_nonsingInv_isRightInverse_of_tail_blockDiagDomCol_diagBound_nonpos
      A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
      hTailDom hTailBound (0 : Fin (m + 1))
  rw [hstage]
  simpa [hPivot1] using hTail

/-- proof step:
    if the supplied stage-1 pivot inverse is the BDD-forced canonical inverse
    of the first Schur tail's leading block, then it is also Mathlib's `⅟`
    inverse for that first-split tail block. -/
theorem
    stage1_pivot_eq_invOf_first_schur_tail_of_pivotInv_eq_nonsingInv_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    [Invertible (blockMatrixFirstSplitA11 (blockSchur A (pivotInv 0)))]
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0)
    (hPivot1 :
      pivotInv 1 =
        nonsingInv r
          ((blockSchur A (pivotInv 0))
            (0 : Fin (m + 1)) (0 : Fin (m + 1)))) :
    pivotInv 1 = ⅟(blockMatrixFirstSplitA11 (blockSchur A (pivotInv 0))) := by
  have hRightStage :=
    stage1_pivot_right_inverse_of_pivotInv_eq_nonsingInv_first_schur_tail_blockDiagDomCol_diagBound_nonpos
      A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
      hTailDom hTailBound hPivot1
  have hstage :=
    stage1_pivot_eq_first_schur_tail_diag A pivotInv
  have hRight :
      IsRightInverse r
        (blockMatrixFirstSplitA11 (blockSchur A (pivotInv 0))) (pivotInv 1) := by
    rw [hstage] at hRightStage
    simpa [blockMatrixFirstSplitA11] using hRightStage
  symm
  change
    (⅟(blockMatrixFirstSplitA11 (blockSchur A (pivotInv 0))) :
      Matrix (Fin r) (Fin r) ℝ) =
    (pivotInv 1 : Matrix (Fin r) (Fin r) ℝ)
  apply invOf_eq_right_inv
  ext i j
  simpa [Matrix.mul_apply] using! hRight i j

/-- proof step:
    determinant nonsingularity of the stage-1 pivot from a BDD
    table on the first Schur tail. -/
theorem
    stage1_pivot_det_ne_zero_of_first_schur_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0) :
    Matrix.det
      (schurStageMatrixBlock A pivotInv 1
        (1 : Fin ((m + 1) + 1))
        (1 : Fin ((m + 1) + 1))) ≠ 0 := by
  have hstage :=
    stage1_pivot_eq_first_schur_tail_diag A pivotInv
  have hTail :=
    first_schur_tail_diag_det_ne_zero_of_tail_blockDiagDomCol_diagBound_nonpos
      A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
      hTailDom hTailBound (0 : Fin (m + 1))
  rw [hstage]
  simpa using hTail

/-- proof step:
    first-two-pivots table for under the BDD recursive handoff.

    This packages the stage-zero canonical inverse bridge and the first Schur
    tail's stage-one bridge into the small active table shape consumed by
    downstream pivot APIs.  It is only a two-pivot dependency, not the full
    all-active Schur-stage pivot table. -/
theorem
    first_two_pivots_right_inverse_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_first_schur_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0)
    (hPivot1 :
      pivotInv 1 =
        nonsingInv r
          ((blockSchur A (pivotInv 0))
            (0 : Fin (m + 1)) (0 : Fin (m + 1)))) :
    ∀ k : Fin 2,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k.val
          ⟨k.val, by omega⟩ ⟨k.val, by omega⟩)
        (pivotInv k.val) := by
  intro k
  fin_cases k
  · have h0 :=
      initial_pivot_right_inverse_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
        (Nat.succ_pos (m + 1)) A pivotInv invDiagBound hPrefix hDom hBound
        hPivot0
    simpa using h0
  · have h1 :=
      stage1_pivot_right_inverse_of_pivotInv_eq_nonsingInv_first_schur_tail_blockDiagDomCol_diagBound_nonpos
        A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
        hTailDom hTailBound hPivot1
    simpa using h1

/-- proof step:
    determinant projection of the first-two-pivots BDD right-inverse table. -/
theorem
    first_two_pivots_det_ne_zero_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_first_schur_tail_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (tailInvDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1))))
    (hTailDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖blockSchur A (pivotInv 0) i j‖) tailInvDiagBound)
    (hTailBound : ∀ j : Fin (m + 1), tailInvDiagBound j ≤ 0)
    (hPivot1 :
      pivotInv 1 =
        nonsingInv r
          ((blockSchur A (pivotInv 0))
            (0 : Fin (m + 1)) (0 : Fin (m + 1)))) :
    ∀ k : Fin 2,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k.val
          ⟨k.val, by omega⟩ ⟨k.val, by omega⟩) ≠ 0 := by
  intro k
  have hRight :=
    first_two_pivots_right_inverse_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_first_schur_tail_blockDiagDomCol_diagBound_nonpos
      A pivotInv invDiagBound tailInvDiagBound hPrefix hDom hBound hPivot0
      hTailDom hTailBound hPivot1 k
  exact
    Matrix.det_ne_zero_of_right_inverse
      (A := schurStageMatrixBlock A pivotInv k.val
        ⟨k.val, by omega⟩ ⟨k.val, by omega⟩)
      (B := pivotInv k.val)
      (by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact hRight i j)

/-- proof step:
    product-index flattened determinant form of the BDD first-Schur-tail
    nonsingularity handoff. -/
theorem
    first_schur_tail_blockMatrixFlat_det_ne_zero_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin ((m + 1) + 1) → Fin ((m + 1) + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin ((m + 1) + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < (m + 1) + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol ((m + 1) + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin ((m + 1) + 1), invDiagBound j ≤ 0)
    (hPivot0 :
      pivotInv 0 =
        nonsingInv r
          (A (0 : Fin ((m + 1) + 1)) (0 : Fin ((m + 1) + 1)))) :
    Matrix.det (blockMatrixFlat (blockSchur A (pivotInv 0))) ≠ 0 := by
  exact
    blockMatrixFlat_det_ne_zero_of_blockMatrixNonsingular
      (blockSchur A (pivotInv 0))
      (first_schur_tail_blockMatrixNonsingular_of_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
        A pivotInv invDiagBound hPrefix hDom hBound hPivot0)

/--
    exact pivot right-inverse certificates also provide the pivot-left
    certificates needed by the matrix-stage reconstruction theorem. -/
theorem pivot_left_inverse_of_pivot_right_inverse
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k)) :
    ∀ k : ℕ, ∀ hk : k < m,
      IsLeftInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  intro k hk
  exact
    isLeftInverse_of_isRightInverse
      (schurStageMatrixBlock A pivotInv k
        ⟨k, hk⟩ ⟨k, hk⟩)
      (pivotInv k) (hPivotRight k hk)

/--
    determinant nonsingularity of one active pivot from its exact
    right-inverse certificate. -/
theorem pivot_det_ne_zero_of_pivot_right_inverse_at
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (k : ℕ) (hk : k < m)
    (hPivotRight :
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k)) :
    Matrix.det
      (schurStageMatrixBlock A pivotInv k
        ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
  exact
    Matrix.det_ne_zero_of_right_inverse
      (A := schurStageMatrixBlock A pivotInv k
        ⟨k, hk⟩ ⟨k, hk⟩)
      (B := pivotInv k)
      (by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact hPivotRight i j)

/--
    determinant nonsingularity of every active pivot from exact
    right-inverse certificates for those pivots. -/
theorem pivot_det_ne_zero_of_pivot_right_inverse
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k)) :
    ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
  intro k hk
  exact
    pivot_det_ne_zero_of_pivot_right_inverse_at
      A pivotInv k hk (hPivotRight k hk)

/--
    recursive tail-lift for active pivot right-inverse tables.

    If the first active pivot has its right-inverse certificate and the first
    Schur tail has the shifted active pivot table, then the original matrix has
    the full active pivot table.  This is the structural recursion bridge
    needed by BDD/source-chain routes; it does not prove the tail table itself. -/
theorem
    pivot_right_inverse_of_initial_pivot_and_first_schur_tail_pivot_right_inverse
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivot0 :
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv 0
          (0 : Fin (m + 1)) (0 : Fin (m + 1)))
        (pivotInv 0))
    (hTail : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv (k + 1))) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  intro k hk
  cases k with
  | zero =>
      simpa using hPivot0
  | succ k =>
      have hkTail : k < m := Nat.succ_lt_succ_iff.mp hk
      have htail := hTail k hkTail
      have hidx :
          (Fin.succ (⟨k, hkTail⟩ : Fin m) : Fin (m + 1)) =
            (⟨k + 1, hk⟩ : Fin (m + 1)) := by
        ext
        rfl
      have hstage :=
        schurStageMatrixBlock_tail_shift
          A pivotInv k (⟨k, hkTail⟩ : Fin m) (⟨k, hkTail⟩ : Fin m)
      simpa [hidx, hstage] using htail

/--
    determinant projection of the recursive tail-lifted active pivot table. -/
theorem
    pivot_det_ne_zero_of_initial_pivot_and_first_schur_tail_pivot_right_inverse
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivot0 :
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv 0
          (0 : Fin (m + 1)) (0 : Fin (m + 1)))
        (pivotInv 0))
    (hTail : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv (k + 1))) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
  exact
    pivot_det_ne_zero_of_pivot_right_inverse A pivotInv
      (pivot_right_inverse_of_initial_pivot_and_first_schur_tail_pivot_right_inverse
        A pivotInv hPivot0 hTail)

/-- proof step:
    BDD initial-pivot specialization of the recursive active pivot-table lift.

    The all-leading-prefix BDD data and `pivotInv 0 = nonsingInv r (A 0 0)`
    discharge the first pivot.  The remaining hypothesis is exactly the shifted
    all-active pivot table for the first Schur tail. -/
theorem
    pivot_right_inverse_of_first_schur_tail_pivot_right_inverse_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin (m + 1), invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 = nonsingInv r (A (0 : Fin (m + 1)) (0 : Fin (m + 1))))
    (hTail : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv (k + 1))) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  have h0 :=
    initial_pivot_right_inverse_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      (Nat.succ_pos m) A pivotInv invDiagBound hPrefix hDom hBound hPivot0
  exact
    pivot_right_inverse_of_initial_pivot_and_first_schur_tail_pivot_right_inverse
      A pivotInv h0 hTail

/-- proof step:
    determinant form of the BDD initial-pivot recursive active pivot-table
    lift. -/
theorem
    pivot_det_ne_zero_of_first_schur_tail_pivot_right_inverse_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin (m + 1), invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 = nonsingInv r (A (0 : Fin (m + 1)) (0 : Fin (m + 1))))
    (hTail : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv (k + 1))) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
  exact
    pivot_det_ne_zero_of_pivot_right_inverse A pivotInv
      (pivot_right_inverse_of_first_schur_tail_pivot_right_inverse_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
        A pivotInv invDiagBound hPrefix hDom hBound hPivot0 hTail)

/--
    if the supplied pivot inverse is Mathlib's `⅟` for each active pivot, then
    it gives the exact pivot right-inverse certificate used by the
    matrix-stage reconstruction wrappers. -/
theorem pivot_right_inverse_of_pivotInv_eq_invOf
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hInv : ∀ k : ℕ, ∀ hk : k < m,
      Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩))
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      letI : Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) := hInv k hk
      pivotInv k =
        ⅟(schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  intro k hk
  let pivot :=
    schurStageMatrixBlock A pivotInv k
      ⟨k, hk⟩ ⟨k, hk⟩
  letI : Invertible pivot := hInv k hk
  exact isRightInverse_of_eq_invOf pivot (pivotInv k) (hPivotInv k hk)

/--
    if the supplied pivot inverse is the repository canonical nonsingular
    inverse of each active pivot, then it gives the exact pivot right-inverse
    certificate used by the matrix-stage reconstruction and growth wrappers. -/
theorem pivot_right_inverse_of_pivotInv_eq_nonsingInv
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv k =
        nonsingInv r
          (schurStageMatrixBlock A pivotInv k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  intro k hk
  rw [hPivotInv k hk]
  exact
    (isInverse_nonsingInv_of_det_ne_zero r
      (schurStageMatrixBlock A pivotInv k
        ⟨k, hk⟩ ⟨k, hk⟩)
      (hPivotDet k hk)).2

/--
    recursive active pivot-table lift where the first Schur tail is given by
    source-style canonical `nonsingInv` pivot data.

    A stage-zero right-inverse certificate plus determinant/equality data for
    every active pivot of the first Schur tail yields the full active pivot
    table for the original matrix. -/
theorem
    pivot_right_inverse_of_initial_pivot_and_first_schur_tail_pivotInv_eq_nonsingInv
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivot0 :
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv 0
          (0 : Fin (m + 1)) (0 : Fin (m + 1)))
        (pivotInv 0))
    (hTailDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hTailPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv (k + 1) =
        nonsingInv r
          (schurStageMatrixBlock
            (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  have hTailRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv (k + 1)) := by
    have hTailCanonical :=
      pivot_right_inverse_of_pivotInv_eq_nonsingInv
        (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1))
        hTailDet
        (by
          intro k hk
          simpa using hTailPivotInv k hk)
    intro k hk
    simpa using hTailCanonical k hk
  exact
    pivot_right_inverse_of_initial_pivot_and_first_schur_tail_pivot_right_inverse
      A pivotInv hPivot0 hTailRight

/--
    determinant projection of the recursive canonical-tail active pivot-table
    lift. -/
theorem
    pivot_det_ne_zero_of_initial_pivot_and_first_schur_tail_pivotInv_eq_nonsingInv
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivot0 :
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv 0
          (0 : Fin (m + 1)) (0 : Fin (m + 1)))
        (pivotInv 0))
    (hTailDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hTailPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv (k + 1) =
        nonsingInv r
          (schurStageMatrixBlock
            (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
  exact
    pivot_det_ne_zero_of_pivot_right_inverse A pivotInv
      (pivot_right_inverse_of_initial_pivot_and_first_schur_tail_pivotInv_eq_nonsingInv
        A pivotInv hPivot0 hTailDet hTailPivotInv)

/-- proof step:
    BDD initial-pivot specialization of the canonical-tail recursive active
    pivot-table lift.

    The all-leading-prefix BDD data and `pivotInv 0 = nonsingInv r (A 0 0)`
    discharge the first pivot.  The first Schur tail is supplied by determinant
    nonzero facts plus the canonical `nonsingInv` equality table. -/
theorem
    pivot_right_inverse_of_first_schur_tail_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin (m + 1), invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 = nonsingInv r (A (0 : Fin (m + 1)) (0 : Fin (m + 1))))
    (hTailDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hTailPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv (k + 1) =
        nonsingInv r
          (schurStageMatrixBlock
            (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  have h0 :=
    initial_pivot_right_inverse_of_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      (Nat.succ_pos m) A pivotInv invDiagBound hPrefix hDom hBound hPivot0
  exact
    pivot_right_inverse_of_initial_pivot_and_first_schur_tail_pivotInv_eq_nonsingInv
      A pivotInv h0 hTailDet hTailPivotInv

/-- proof step:
    determinant form of the BDD initial-pivot canonical-tail recursive active
    pivot-table lift. -/
theorem
    pivot_det_ne_zero_of_first_schur_tail_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
    {m r : ℕ}
    (A : Fin (m + 1) → Fin (m + 1) → Fin r → Fin r → ℝ)
    (pivotInv : ℕ → Fin r → Fin r → ℝ)
    (invDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular (leadingBlockPrefix A p hp))
    (hDom : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖A i j‖) invDiagBound)
    (hBound : ∀ j : Fin (m + 1), invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 = nonsingInv r (A (0 : Fin (m + 1)) (0 : Fin (m + 1))))
    (hTailDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hTailPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv (k + 1) =
        nonsingInv r
          (schurStageMatrixBlock
            (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
  exact
    pivot_det_ne_zero_of_pivot_right_inverse A pivotInv
      (pivot_right_inverse_of_first_schur_tail_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
        A pivotInv invDiagBound hPrefix hDom hBound hPivot0 hTailDet hTailPivotInv)

/-- proof step:
    matrix-`∞` BDD specialization of the canonical-tail recursive active
    pivot-table lift.

    This is the source-facing matrix-norm version of
    `...blockDiagDomCol_diagBound_nonpos`: it transports the `∞` operator-norm
    column-BDD hypothesis to the finite-function block norm and then reuses the
    existing first-Schur-tail canonical `nonsingInv` pivot lift. -/
theorem
    pivot_right_inverse_of_first_schur_tail_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_infNorm_diagBound_nonpos
    {m r : ℕ} (hr : 0 < r)
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (invDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular
        (leadingBlockPrefix (fun i j a b => A i j a b) p hp))
    (hDom : IsBlockDiagDomCol (m + 1)
      (fun i j : Fin (m + 1) => infNorm (A i j)) invDiagBound)
    (hBound : ∀ j : Fin (m + 1), invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 =
      nonsingInv r (A (0 : Fin (m + 1)) (0 : Fin (m + 1))))
    (hTailDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hTailPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv (k + 1) =
        nonsingInv r
          (schurStageMatrixBlock
            (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k) := by
  let Afn : Fin (m + 1) → Fin (m + 1) → Fin r → Fin r → ℝ :=
    fun i j a b => A i j a b
  let pivotFn : ℕ → Fin r → Fin r → ℝ :=
    fun k a b => pivotInv k a b
  have hPrefixFn : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular (leadingBlockPrefix Afn p hp) := by
    intro p hp
    simpa [Afn] using hPrefix p hp
  have hDomPi : IsBlockDiagDomCol (m + 1)
      (fun i j => ‖Afn i j‖) invDiagBound := by
    simpa [Afn] using
      (blockDiagDomCol_piNorm_of_infNorm hr A invDiagBound hDom)
  have hPivot0Fn :
      pivotFn 0 =
        nonsingInv r (Afn (0 : Fin (m + 1)) (0 : Fin (m + 1))) := by
    simpa [Afn, pivotFn] using! hPivot0
  have hTailDetFn : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock
          (blockSchur Afn (pivotFn 0)) (fun q => pivotFn (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
    intro k hk
    simpa [Afn, pivotFn] using hTailDet k hk
  have hTailPivotInvFn : ∀ k : ℕ, ∀ hk : k < m,
      pivotFn (k + 1) =
        nonsingInv r
          (schurStageMatrixBlock
            (blockSchur Afn (pivotFn 0)) (fun q => pivotFn (q + 1)) k
            ⟨k, hk⟩ ⟨k, hk⟩) := by
    intro k hk
    simpa [Afn, pivotFn] using! hTailPivotInv k hk
  have hPivotRightFn :=
    pivot_right_inverse_of_first_schur_tail_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_diagBound_nonpos
      Afn pivotFn invDiagBound hPrefixFn hDomPi hBound hPivot0Fn
      hTailDetFn hTailPivotInvFn
  intro k hk
  simpa [Afn, pivotFn] using hPivotRightFn k hk

/-- proof step:
    determinant projection of the matrix-`∞` BDD canonical-tail recursive
    active pivot-table lift. -/
theorem
    pivot_det_ne_zero_of_first_schur_tail_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_infNorm_diagBound_nonpos
    {m r : ℕ} (hr : 0 < r)
    (A : Fin (m + 1) → Fin (m + 1) → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (invDiagBound : Fin (m + 1) → ℝ)
    (hPrefix : ∀ p : ℕ, ∀ hp : p < m + 1,
      BlockMatrixNonsingular
        (leadingBlockPrefix (fun i j a b => A i j a b) p hp))
    (hDom : IsBlockDiagDomCol (m + 1)
      (fun i j : Fin (m + 1) => infNorm (A i j)) invDiagBound)
    (hBound : ∀ j : Fin (m + 1), invDiagBound j ≤ 0)
    (hPivot0 : pivotInv 0 =
      nonsingInv r (A (0 : Fin (m + 1)) (0 : Fin (m + 1))))
    (hTailDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock
          (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hTailPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv (k + 1) =
        nonsingInv r
          (schurStageMatrixBlock
            (blockSchur A (pivotInv 0)) (fun q => pivotInv (q + 1)) k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ k : ℕ, ∀ hk : k < m + 1,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0 := by
  exact
    pivot_det_ne_zero_of_pivot_right_inverse A pivotInv
      (pivot_right_inverse_of_first_schur_tail_pivotInv_eq_nonsingInv_all_leadingBlockPrefixes_blockDiagDomCol_infNorm_diagBound_nonpos
        hr A pivotInv invDiagBound hPrefix hDom hBound hPivot0 hTailDet
        hTailPivotInv)

/--
    the assembled matrix-product stage factors satisfy `BlockLUFactSpec` from
    exact pivot right-inverse certificates. -/
theorem matrixStages_blockLUFactSpec_of_pivot_right_inverse
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k)) :
    BlockLUFactSpec m r A
      (lowerFromMatrixStages A pivotInv)
      (upperFromMatrixStages A pivotInv) := by
  exact
    matrixStages_blockLUFactSpec_of_pivot_left_inverse
      A pivotInv
      (pivot_left_inverse_of_pivot_right_inverse
        A pivotInv hPivotRight)

/--
    `BlockLUFactSpec` for the assembled matrix-product stage factors when the
    supplied pivot inverse is exactly Mathlib's `⅟` for every active pivot. -/
theorem matrixStages_blockLUFactSpec_of_pivotInv_eq_invOf
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hInv : ∀ k : ℕ, ∀ hk : k < m,
      Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩))
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      letI : Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) := hInv k hk
      pivotInv k =
        ⅟(schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)) :
    BlockLUFactSpec m r A
      (lowerFromMatrixStages A pivotInv)
      (upperFromMatrixStages A pivotInv) := by
  exact
    matrixStages_blockLUFactSpec_of_pivot_right_inverse
      A pivotInv
      (pivot_right_inverse_of_pivotInv_eq_invOf
        A pivotInv hInv hPivotInv)

/--
    `BlockLUFactSpec` for the assembled matrix-product stage factors when the
    supplied pivot inverse is the repository canonical nonsingular inverse of
    every active pivot. -/
theorem matrixStages_blockLUFactSpec_of_pivotInv_eq_nonsingInv
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv k =
        nonsingInv r
          (schurStageMatrixBlock A pivotInv k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    BlockLUFactSpec m r A
      (lowerFromMatrixStages A pivotInv)
      (upperFromMatrixStages A pivotInv) := by
  exact
    matrixStages_blockLUFactSpec_of_pivot_right_inverse
      A pivotInv
      (pivot_right_inverse_of_pivotInv_eq_nonsingInv
        A pivotInv hPivotDet hPivotInv)

/-- Product-entry form of the matrix-stage reconstruction from
    exact pivot right-inverse certificates. -/
theorem matrixStages_product_eq_of_pivot_right_inverse
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k)) :
    ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages A pivotInv i k s l *
          upperFromMatrixStages A pivotInv k j l t =
        A i j s t := by
  exact
    (matrixStages_blockLUFactSpec_of_pivot_right_inverse
      A pivotInv hPivotRight).product_eq

/-- Product-entry form of the matrix-stage reconstruction when
    the supplied pivot inverse is Mathlib's `⅟` for every active pivot. -/
theorem matrixStages_product_eq_of_pivotInv_eq_invOf
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hInv : ∀ k : ℕ, ∀ hk : k < m,
      Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩))
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      letI : Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) := hInv k hk
      pivotInv k =
        ⅟(schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages A pivotInv i k s l *
          upperFromMatrixStages A pivotInv k j l t =
        A i j s t := by
  exact
    (matrixStages_blockLUFactSpec_of_pivotInv_eq_invOf
      A pivotInv hInv hPivotInv).product_eq

/-- Product-entry form of the matrix-stage reconstruction when
    the supplied pivot inverse is the repository canonical nonsingular inverse
    of every active pivot. -/
theorem matrixStages_product_eq_of_pivotInv_eq_nonsingInv
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hPivotDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv k =
        nonsingInv r
          (schurStageMatrixBlock A pivotInv k
            ⟨k, hk⟩ ⟨k, hk⟩)) :
    ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages A pivotInv i k s l *
          upperFromMatrixStages A pivotInv k j l t =
        A i j s t := by
  exact
    (matrixStages_blockLUFactSpec_of_pivotInv_eq_nonsingInv
      A pivotInv hPivotDet hPivotInv).product_eq

/-- The assembled matrix-stage lower factor is bounded once each
    stage multiplier is bounded and the common bound also covers the identity
    diagonal. -/
theorem lowerFromMatrixStages_blockMaxNorm_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {C : ℝ}
    (hId : 1 ≤ C)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock A pivotInv j.val i j *
            pivotInv j.val) ≤ C) :
    blockMaxNorm hm hr
        (lowerFromMatrixStages A pivotInv) ≤ C := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hId
  apply blockMaxNorm_le_of_entry_abs_le
  intro i j s t
  by_cases hji : j.val < i.val
  · exact le_trans
      (by
        simpa [lowerFromMatrixStages, hji] using
          entry_le_maxEntryNorm hr
            (schurStageMatrixBlock A pivotInv j.val i j *
              pivotInv j.val) s t)
      (hLower i j hji)
  · by_cases hij : i = j
    · subst j
      by_cases hst : s = t
      · simpa [lowerFromMatrixStages, hji, idBlock, hst]
          using hId
      · simpa [lowerFromMatrixStages, hji, idBlock, hst,
          abs_of_nonneg hC0] using hC0
    · simpa [lowerFromMatrixStages, hji, hij, zeroBlock,
        abs_of_nonneg hC0] using hC0

/-- Product bound for the assembled matrix-stage `L` and `U`
    factors.

    This is the full-factor wrapper around
    `lowerFromMatrixStages_blockMaxNorm_bound`: per-stage
    multiplier bounds control the assembled lower factor, while any supplied
    upper-factor bound controls the assembled upper factor. -/
theorem matrixStages_LU_product_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {C_L C_U : ℝ}
    (hId : 1 ≤ C_L)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock A pivotInv j.val i j *
            pivotInv j.val) ≤ C_L)
    (hUpper :
      blockMaxNorm hm hr (upperFromMatrixStages A pivotInv) ≤
        C_U) :
    blockMaxNorm hm hr (lowerFromMatrixStages A pivotInv) *
        blockMaxNorm hm hr (upperFromMatrixStages A pivotInv) ≤
      C_L * C_U := by
  have hL :
      blockMaxNorm hm hr (lowerFromMatrixStages A pivotInv) ≤
        C_L :=
    lowerFromMatrixStages_blockMaxNorm_bound
      hm hr A pivotInv hId hLower
  exact mul_le_mul hL hUpper
    (blockMaxNorm_nonneg hm hr (upperFromMatrixStages A pivotInv))
    (le_trans zero_le_one hId)

/-- The assembled matrix-stage factors satisfy the standard
    block-LU specification once their block product is known to reconstruct the
    input.  The triangular shape obligations are discharged directly from the
    definitions of `lowerFromMatrixStages` and
    `upperFromMatrixStages`; the remaining hypothesis is
    the genuine stage-product reconstruction fact. -/
theorem matrixStages_blockLUFactSpec_of_product_eq
    {m r : ℕ}
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hprod : ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages A pivotInv i k s l *
          upperFromMatrixStages A pivotInv k j l t =
        A i j s t) :
    BlockLUFactSpec m r A
      (lowerFromMatrixStages A pivotInv)
      (upperFromMatrixStages A pivotInv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact lowerFromMatrixStages_diag A pivotInv i
  · intro i j hij
    exact lowerFromMatrixStages_upper_zero A pivotInv hij
  · intro i j hji
    exact upperFromMatrixStages_lower_zero A pivotInv hji
  · intro i j s t
    exact hprod i j s t

/-- Product-bound witness theorem for the assembled matrix-stage
    factors.

    This packages the concrete assembled factors behind `BlockLUFactSpec` and
    attaches the existing `L*U` product bound.  It is intentionally conditional
    on the true reconstruction equality for the stage table. -/
theorem matrixStages_exists_blockLUFact_product_bound
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {C_L C_U : ℝ}
    (hprod : ∀ (i j : Fin m) (s t : Fin r),
      ∑ k : Fin m, ∑ l : Fin r,
        lowerFromMatrixStages A pivotInv i k s l *
          upperFromMatrixStages A pivotInv k j l t =
        A i j s t)
    (hId : 1 ≤ C_L)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock A pivotInv j.val i j *
            pivotInv j.val) ≤ C_L)
    (hUpper :
      blockMaxNorm hm hr (upperFromMatrixStages A pivotInv) ≤
        C_U) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r A L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤ C_L * C_U := by
  let L : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    lowerFromMatrixStages A pivotInv
  let U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ :=
    upperFromMatrixStages A pivotInv
  refine ⟨L, U, ?_, ?_⟩
  · simpa [L, U] using
      matrixStages_blockLUFactSpec_of_product_eq
        A pivotInv hprod
  · simpa [L, U] using
      matrixStages_LU_product_bound
        hm hr A pivotInv hId hLower hUpper

/-- Product-bound witness theorem for the assembled matrix-stage
    factors from explicit pivot-left-inverse certificates. -/
theorem
    matrixStages_exists_blockLUFact_product_bound_of_pivot_left_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {C_L C_U : ℝ}
    (hPivotLeft : ∀ k : ℕ, ∀ hk : k < m,
      IsLeftInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hId : 1 ≤ C_L)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock A pivotInv j.val i j *
            pivotInv j.val) ≤ C_L)
    (hUpper :
      blockMaxNorm hm hr (upperFromMatrixStages A pivotInv) ≤
        C_U) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r A L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤ C_L * C_U := by
  exact
    matrixStages_exists_blockLUFact_product_bound
      hm hr A pivotInv
      (matrixStages_product_eq_of_pivot_left_inverse
        A pivotInv hPivotLeft)
      hId hLower hUpper

/-- Product-bound witness theorem for the assembled matrix-stage
    factors from exact pivot right-inverse certificates. -/
theorem
    matrixStages_exists_blockLUFact_product_bound_of_pivot_right_inverse
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {C_L C_U : ℝ}
    (hPivotRight : ∀ k : ℕ, ∀ hk : k < m,
      IsRightInverse r
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩)
        (pivotInv k))
    (hId : 1 ≤ C_L)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock A pivotInv j.val i j *
            pivotInv j.val) ≤ C_L)
    (hUpper :
      blockMaxNorm hm hr (upperFromMatrixStages A pivotInv) ≤
        C_U) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r A L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤ C_L * C_U := by
  exact
    matrixStages_exists_blockLUFact_product_bound
      hm hr A pivotInv
      (matrixStages_product_eq_of_pivot_right_inverse
        A pivotInv hPivotRight)
      hId hLower hUpper

/-- Product-bound witness theorem for the assembled matrix-stage
    factors when each supplied pivot inverse is Mathlib's `⅟` for the active
    pivot. -/
theorem
    matrixStages_exists_blockLUFact_product_bound_of_pivotInv_eq_invOf
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {C_L C_U : ℝ}
    (hInv : ∀ k : ℕ, ∀ hk : k < m,
      Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩))
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      letI : Invertible
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) := hInv k hk
      pivotInv k =
        ⅟(schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩))
    (hId : 1 ≤ C_L)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock A pivotInv j.val i j *
            pivotInv j.val) ≤ C_L)
    (hUpper :
      blockMaxNorm hm hr (upperFromMatrixStages A pivotInv) ≤
        C_U) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r A L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤ C_L * C_U := by
  exact
    matrixStages_exists_blockLUFact_product_bound
      hm hr A pivotInv
      (matrixStages_product_eq_of_pivotInv_eq_invOf
        A pivotInv hInv hPivotInv)
      hId hLower hUpper

/-- Product-bound witness theorem for the assembled matrix-stage
    factors when each supplied pivot inverse is the repository canonical
    nonsingular inverse of the active pivot. -/
theorem
    matrixStages_exists_blockLUFact_product_bound_of_pivotInv_eq_nonsingInv
    {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (A : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ)
    (pivotInv : ℕ → Matrix (Fin r) (Fin r) ℝ)
    {C_L C_U : ℝ}
    (hPivotDet : ∀ k : ℕ, ∀ hk : k < m,
      Matrix.det
        (schurStageMatrixBlock A pivotInv k
          ⟨k, hk⟩ ⟨k, hk⟩) ≠ 0)
    (hPivotInv : ∀ k : ℕ, ∀ hk : k < m,
      pivotInv k =
        nonsingInv r
          (schurStageMatrixBlock A pivotInv k
            ⟨k, hk⟩ ⟨k, hk⟩))
    (hId : 1 ≤ C_L)
    (hLower : ∀ i j : Fin m, j.val < i.val →
      maxEntryNorm hr
          (schurStageMatrixBlock A pivotInv j.val i j *
            pivotInv j.val) ≤ C_L)
    (hUpper :
      blockMaxNorm hm hr (upperFromMatrixStages A pivotInv) ≤
        C_U) :
    ∃ L U : Fin m → Fin m → Matrix (Fin r) (Fin r) ℝ,
      BlockLUFactSpec m r A L U ∧
        blockMaxNorm hm hr L * blockMaxNorm hm hr U ≤ C_L * C_U := by
  exact
    matrixStages_exists_blockLUFact_product_bound
      hm hr A pivotInv
      (matrixStages_product_eq_of_pivotInv_eq_nonsingInv
        A pivotInv hPivotDet hPivotInv)
      hId hLower hUpper

end NumStability
