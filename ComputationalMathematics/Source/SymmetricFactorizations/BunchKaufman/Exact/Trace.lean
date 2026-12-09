import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.MixedPivot
import ComputationalMathematics.Source.SymmetricFactorizations.Bunch.ExactTrace
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.ActualSelector
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.RookPivoting

/-!
# BunchKaufmanExactTrace

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# Recursive exact active-submatrix trace

The first pivot is chosen on the active matrix. The block LDLᵀ
construction then repeats the same choice on the
Schur complement.  This module performs that recursion.  Every constructor
records the branch computed by the finite argmax selector, applies the printed
symmetric interchange, and consumes exactly one or two active indices.

In the `noAction` branch, the active column already has zero off-diagonal
entries. The recursion sets that column aside without dividing by its pivot.
-/

namespace NumStability

open SymmetricIndefiniteAnalysis.Mixed

abbrev BunchKaufmanMatrix (n : ℕ) := Fin n → Fin n → ℝ

/-- The trailing principal block used when reports that the
leading off-diagonal column is zero. -/
def bunchKaufmanNoActionTail {n : ℕ}
    (A : BunchKaufmanMatrix (n + 1)) :
    BunchKaufmanMatrix n :=
  fun i j => A i.succ j.succ

theorem bunchKaufmanNoActionTail_symmetric {n : ℕ}
    (A : BunchKaufmanMatrix (n + 1))
    (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (bunchKaufmanNoActionTail A) := by
  intro i j
  exact hA i.succ j.succ

/-- The active matrix after the symmetric interchange selected by Algorithm
11.2.  This definition is used only at dimensions at least two. -/
noncomputable def bunchKaufmanExactActive {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2)) :
    BunchKaufmanMatrix (n + 2) :=
  bunchKaufmanFirstPermutedMatrix (by omega)
    symmetricFactorBunchParlettAlpha A

theorem bunchKaufmanExactActive_symmetric {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (bunchKaufmanExactActive A) := by
  exact bunchKaufmanFirstPermutedMatrix_symmetric
    (by omega) symmetricFactorBunchParlettAlpha A hA

/-- Exact one-by-one Schur complement of the matrix after the selected
symmetric interchange. -/
noncomputable def bunchKaufmanExactSchurOne {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2)) :
    BunchKaufmanMatrix (n + 1) :=
  bunchSchurOne (bunchKaufmanExactActive A)

theorem bunchKaufmanExactSchurOne_symmetric {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (bunchKaufmanExactSchurOne A) := by
  exact bunchSchurOne_symmetric _
    (bunchKaufmanExactActive_symmetric A hA)

/-- Exact two-by-two Schur complement of the matrix after the selected
symmetric interchange. -/
noncomputable def bunchKaufmanExactSchurTwo {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2)) :
    BunchKaufmanMatrix n :=
  bunchSchurTwo (bunchKaufmanExactActive A)

theorem bunchKaufmanExactSchurTwo_symmetric {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (bunchKaufmanExactSchurTwo A) := by
  exact bunchSchurTwo_symmetric _
    (bunchKaufmanExactActive_symmetric A hA)

/-- On a one-dimensional active matrix the finite selector necessarily takes
the source `noAction` branch. -/
theorem bunchKaufmanFirstBranch_finOne
    (A : BunchKaufmanMatrix 1) :
    bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.noAction := by
  have harg : rookColumnArgmax A
      (firstIndex (by omega)) =
      firstIndex (by omega) := Subsingleton.elim _ _
  have hω : bunchKaufmanOmegaOne (by omega) A = 0 := by
    simp [bunchKaufmanOmegaOne,
      rookColumnMax, harg]
  simp [bunchKaufmanFirstBranch, hω]

private theorem bunchKaufmanOmegaOne_pos_of_branch
    {n : ℕ} (hn : 0 < n) (A : BunchKaufmanMatrix n)
    {branch : BunchKaufmanCase}
    (hbranch : branch ≠ BunchKaufmanCase.noAction)
    (hsel : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = branch) :
    0 < bunchKaufmanOmegaOne hn A := by
  have hcase := bunchKaufmanFirstBranch_spec
    hn symmetricFactorBunchParlettAlpha A
  rw [hsel] at hcase
  cases branch <;> simp_all [bunchKaufmanPartialPivotCase,
    BunchKaufmanPartialPivotCase]
  all_goals
    exact lt_of_le_of_ne
      (bunchKaufmanOmegaOne_nonneg hn A) (Ne.symm hcase.1)

/-- At every non-no-action stage, the row/column maximum in the selected row
is positive.  This is the symmetry bridge from the attained first-column
maximum to `omega_r`. -/
theorem bunchKaufmanOmegaRow_pos_of_branch {n : ℕ}
    (hn : 0 < n) (A : BunchKaufmanMatrix n)
    (hA : IsSymmetricFiniteMatrix A) {branch : BunchKaufmanCase}
    (hbranch : branch ≠ BunchKaufmanCase.noAction)
    (hsel : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = branch) :
    0 < bunchKaufmanOmegaRow hn A := by
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  let ω₁ := bunchKaufmanOmegaOne hn A
  have hω₁ : 0 < ω₁ :=
    bunchKaufmanOmegaOne_pos_of_branch hn A hbranch hsel
  have hω₁ne : bunchKaufmanOmegaOne hn A ≠ 0 :=
    ne_of_gt hω₁
  have hr : r ≠ i₀ :=
    bunchKaufmanMaxRow_ne_first_of_omegaOne_ne_zero
      hn A hω₁ne
  have hattain : |A r i₀| = ω₁ :=
    bunchKaufmanMaxRow_attains_omegaOne hn A hω₁ne
  have hmax := rookColumnMax_spec A r i₀
  have hle : ω₁ ≤ bunchKaufmanOmegaRow hn A := by
    calc
      ω₁ = |A r i₀| := hattain.symm
      _ = |A i₀ r| := by rw [hA i₀ r]
      _ ≤ bunchKaufmanOmegaRow hn A := by
        simpa [bunchKaufmanOmegaRow, r, i₀, Ne.symm hr] using hmax
  exact lt_of_lt_of_le hω₁ hle

/-- Cases (1) and (2) select a nonzero leading scalar pivot. -/
theorem bunchKaufmanCase1_pivot_ne_zero {n : ℕ}
    (hn : 0 < n) (A : BunchKaufmanMatrix n)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case1) :
    A (firstIndex hn) (firstIndex hn) ≠ 0 := by
  have hcase := bunchKaufmanFirstBranch_spec
    hn symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  apply bunch_kaufman_case1_pivot_ne_zero
    symmetricFactorBunchParlettAlpha
    (A (firstIndex hn) (firstIndex hn))
    (A (bunchKaufmanMaxRow hn A)
      (bunchKaufmanMaxRow hn A))
    (bunchKaufmanOmegaOne hn A)
    (bunchKaufmanOmegaRow hn A)
  · simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos
  · exact bunchKaufmanOmegaOne_pos_of_branch hn A (by simp) hbranch
  · exact hcase

theorem bunchKaufmanCase2_pivot_ne_zero {n : ℕ}
    (hn : 0 < n) (A : BunchKaufmanMatrix n)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case2) :
    A (firstIndex hn) (firstIndex hn) ≠ 0 := by
  have hcase := bunchKaufmanFirstBranch_spec
    hn symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  apply bunch_kaufman_case2_pivot_ne_zero
    symmetricFactorBunchParlettAlpha
    (A (firstIndex hn) (firstIndex hn))
    (A (bunchKaufmanMaxRow hn A)
      (bunchKaufmanMaxRow hn A))
    (bunchKaufmanOmegaOne hn A)
    (bunchKaufmanOmegaRow hn A)
  · simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos
  · exact bunchKaufmanOmegaOne_pos_of_branch hn A (by simp) hbranch
  · exact hcase

/-- Case (3) selects a nonzero `a_rr` after its symmetric interchange. -/
theorem bunchKaufmanCase3_pivot_ne_zero {n : ℕ}
    (hn : 0 < n) (A : BunchKaufmanMatrix n)
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case3) :
    A (bunchKaufmanMaxRow hn A)
      (bunchKaufmanMaxRow hn A) ≠ 0 := by
  have hcase := bunchKaufmanFirstBranch_spec
    hn symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  apply bunch_kaufman_case3_pivot_ne_zero
    symmetricFactorBunchParlettAlpha
    (A (firstIndex hn) (firstIndex hn))
    (A (bunchKaufmanMaxRow hn A)
      (bunchKaufmanMaxRow hn A))
    (bunchKaufmanOmegaOne hn A)
    (bunchKaufmanOmegaRow hn A)
  · simpa [symmetricFactorBunchParlettAlpha] using bunch_parlett_alpha_pos
  · exact bunchKaufmanOmegaRow_pos_of_branch hn A hA (by simp) hbranch
  · exact hcase

/-- Case (4) selects a genuinely nonsingular two-by-two pivot block. -/
theorem bunchKaufmanCase4_det_ne_zero {n : ℕ}
    (hn : 0 < n) (A : BunchKaufmanMatrix n)
    (hbranch : bunchKaufmanFirstBranch hn
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4) :
    let i₀ := firstIndex hn
    let r := bunchKaufmanMaxRow hn A
    A i₀ i₀ * A r r - A r i₀ ^ 2 ≠ 0 := by
  let i₀ := firstIndex hn
  let r := bunchKaufmanMaxRow hn A
  let ω₁ := bunchKaufmanOmegaOne hn A
  let ωr := bunchKaufmanOmegaRow hn A
  have hcase := bunchKaufmanFirstBranch_spec
    hn symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  have hω₁ : 0 < ω₁ :=
    bunchKaufmanOmegaOne_pos_of_branch hn A (by simp) hbranch
  have hattain : |A r i₀| = ω₁ :=
    bunchKaufmanMaxRow_attains_omegaOne hn A (ne_of_gt hω₁)
  exact bunch_kaufman_case4_twoByTwo_det_ne_zero
    (A i₀ i₀) (A r i₀) (A r r) ω₁ ωr hω₁ hcase hattain

/-- Cases (1) and (2) prescribe the identity interchange. -/
theorem bunchKaufmanExactActive_eq_of_case1_or_case2 {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2))
    (hbranch :
      bunchKaufmanFirstBranch (by omega)
          symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case1 ∨
        bunchKaufmanFirstBranch (by omega)
          symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case2) :
    bunchKaufmanExactActive A = A := by
  rcases hbranch with hbranch | hbranch
  · funext i j
    simp [bunchKaufmanExactActive,
      bunchKaufmanFirstPermutedMatrix,
      bunchKaufmanFirstPerm, hbranch]
  · funext i j
    simp [bunchKaufmanExactActive,
      bunchKaufmanFirstPermutedMatrix,
      bunchKaufmanFirstPerm, hbranch]

/-- In case (3), the selected `a_rr` is the leading scalar pivot after the
printed symmetric interchange. -/
theorem bunchKaufmanExactActive_case3_pivot {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2))
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case3) :
    bunchKaufmanExactActive A 0 0 =
      A (bunchKaufmanMaxRow (by omega) A)
        (bunchKaufmanMaxRow (by omega) A) := by
  simp [bunchKaufmanExactActive,
    bunchKaufmanFirstPermutedMatrix,
    bunchKaufmanFirstPerm, hbranch]

/-- In case (4), the source-order selected block `(first,r)` is exactly the
leading block of the symmetrically permuted active matrix used by the recursive
Schur complement. -/
theorem bunchKaufmanSelectedTwoBlock_eq_activeLeading {n : ℕ}
    (A : BunchKaufmanMatrix (n + 2))
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4) :
    ∀ p q : Fin 2,
      bunchKaufmanSelectedTwoBlock (by omega) A p q =
        bunchKaufmanExactActive A (embedTwo n p) (embedTwo n q) := by
  have hcase := bunchKaufmanFirstBranch_spec
    (by omega) symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  have hr := bunchKaufmanMaxRow_ne_first_of_omegaOne_ne_zero
    (by omega) A hcase.1
  have hr0 : bunchKaufmanMaxRow (by omega) A ≠
      (0 : Fin (n + 2)) := by
    simpa [firstIndex] using hr
  have hswap0 :
      Equiv.swap (1 : Fin (n + 2))
          (bunchKaufmanMaxRow (by omega) A) 0 = 0 := by
    exact Equiv.swap_apply_of_ne_of_ne (x := (0 : Fin (n + 2)))
      (show (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) by
        apply Fin.ne_of_val_ne
        norm_num)
      (Ne.symm hr0)
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp [bunchKaufmanSelectedTwoBlock,
      bunchKaufmanExactActive,
      bunchKaufmanFirstPermutedMatrix,
      bunchKaufmanFirstPerm, hbranch,
      firstIndex, hswap0]
  all_goals rfl

/-- A literal recursive execution trace for. Branch evidence
is an equality to the computed finite selector, never an assumed schedule.
The index in each constructor makes termination structural. -/
inductive ExactBunchKaufmanPivotTrace :
    {n : ℕ} → (A : BunchKaufmanMatrix n) → Type
  | nil (A : BunchKaufmanMatrix 0) :
      ExactBunchKaufmanPivotTrace A
  | noAction {n : ℕ} (A : BunchKaufmanMatrix (n + 1))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.noAction)
      (tail : ExactBunchKaufmanPivotTrace
        (bunchKaufmanNoActionTail A)) :
      ExactBunchKaufmanPivotTrace A
  | case1 {n : ℕ} (A : BunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case1)
      (tail : ExactBunchKaufmanPivotTrace
        (bunchKaufmanExactSchurOne A)) :
      ExactBunchKaufmanPivotTrace A
  | case2 {n : ℕ} (A : BunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case2)
      (tail : ExactBunchKaufmanPivotTrace
        (bunchKaufmanExactSchurOne A)) :
      ExactBunchKaufmanPivotTrace A
  | case3 {n : ℕ} (A : BunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case3)
      (tail : ExactBunchKaufmanPivotTrace
        (bunchKaufmanExactSchurOne A)) :
      ExactBunchKaufmanPivotTrace A
  | case4 {n : ℕ} (A : BunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
      (tail : ExactBunchKaufmanPivotTrace
        (bunchKaufmanExactSchurTwo A)) :
      ExactBunchKaufmanPivotTrace A

namespace ExactBunchKaufmanPivotTrace

/-- The actual block-width schedule extracted from the recursive execution. -/
noncomputable def schedule : {n : ℕ} →
    {A : BunchKaufmanMatrix n} →
    ExactBunchKaufmanPivotTrace A → PivotSchedule n
  | _, _, .nil _ => .nil
  | _, _, .noAction _ _ _ tail => tail.schedule.consOne
  | _, _, .case1 _ _ _ tail => tail.schedule.consOne
  | _, _, .case2 _ _ _ tail => tail.schedule.consOne
  | _, _, .case3 _ _ _ tail => tail.schedule.consOne
  | _, _, .case4 _ _ _ tail => tail.schedule.consTwo

/-- Block widths in execution order. -/
noncomputable def widths : {n : ℕ} →
    {A : BunchKaufmanMatrix n} →
    ExactBunchKaufmanPivotTrace A → List ℕ
  | _, _, .nil _ => []
  | _, _, .noAction _ _ _ tail => 1 :: tail.widths
  | _, _, .case1 _ _ _ tail => 1 :: tail.widths
  | _, _, .case2 _ _ _ tail => 1 :: tail.widths
  | _, _, .case3 _ _ _ tail => 1 :: tail.widths
  | _, _, .case4 _ _ _ tail => 2 :: tail.widths

/-- Termination/accounting theorem: the recursively selected widths consume
exactly the dimension of the original active matrix. -/
@[simp] theorem widths_sum : {n : ℕ} →
    {A : BunchKaufmanMatrix n} →
    (trace : ExactBunchKaufmanPivotTrace A) → trace.widths.sum = n
  | _, _, .nil _ => by simp [widths]
  | _, _, .noAction _ _ _ tail => by
      simp [widths, widths_sum tail]
      omega
  | _, _, .case1 _ _ _ tail => by
      simp [widths, widths_sum tail]
      omega
  | _, _, .case2 _ _ _ tail => by
      simp [widths, widths_sum tail]
      omega
  | _, _, .case3 _ _ _ tail => by
      simp [widths, widths_sum tail]
      omega
  | _, _, .case4 _ _ _ tail => by
      simp [widths, widths_sum tail]
      omega

/-- Every active matrix carried by the trace is symmetric. -/
theorem symmetric : {n : ℕ} → {A : BunchKaufmanMatrix n} →
    ExactBunchKaufmanPivotTrace A → IsSymmetricFiniteMatrix A
  | _, _, .nil A => by intro i; exact Fin.elim0 i
  | _, _, .noAction _ hA _ _ => hA
  | _, _, .case1 _ hA _ _ => hA
  | _, _, .case2 _ hA _ _ => hA
  | _, _, .case3 _ hA _ _ => hA
  | _, _, .case4 _ hA _ _ => hA

/-- The first-stage map recorded by a trace is always a genuine permutation.
The no-action branch uses the identity; all other branches use precisely the
interchange computed by. -/
noncomputable def firstPerm : {n : ℕ} →
    {A : BunchKaufmanMatrix n} →
    ExactBunchKaufmanPivotTrace A → Equiv.Perm (Fin n)
  | _, _, .nil _ => Equiv.refl _
  | _, _, .noAction _ _ _ _ => Equiv.refl _
  | _, _, .case1 A _ _ _ =>
      bunchKaufmanFirstPerm (by omega)
        symmetricFactorBunchParlettAlpha A
  | _, _, .case2 A _ _ _ =>
      bunchKaufmanFirstPerm (by omega)
        symmetricFactorBunchParlettAlpha A
  | _, _, .case3 A _ _ _ =>
      bunchKaufmanFirstPerm (by omega)
        symmetricFactorBunchParlettAlpha A
  | _, _, .case4 A _ _ _ =>
      bunchKaufmanFirstPerm (by omega)
        symmetricFactorBunchParlettAlpha A

theorem firstPerm_injective {n : ℕ} {A : BunchKaufmanMatrix n}
    (trace : ExactBunchKaufmanPivotTrace A) :
    Function.Injective trace.firstPerm :=
  trace.firstPerm.injective

/-- Symmetric permutation at the current stage preserves symmetry. -/
theorem firstPermuted_symmetric {n : ℕ}
    {A : BunchKaufmanMatrix n}
    (trace : ExactBunchKaufmanPivotTrace A) :
    IsSymmetricFiniteMatrix (fun i j => A (trace.firstPerm i) (trace.firstPerm j)) := by
  intro i j
  exact trace.symmetric _ _

/-- The source no-action branch really has a zero leading off-diagonal column
and, by symmetry, a zero leading off-diagonal row. -/
theorem noAction_offDiagonal_zero {n : ℕ}
    (A : BunchKaufmanMatrix (n + 1))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.noAction) :
    ∀ j : Fin (n + 1),
      j ≠ firstIndex (by omega) →
      A j (firstIndex (by omega)) = 0 ∧
        A (firstIndex (by omega)) j = 0 := by
  intro j hj
  have hcase := bunchKaufmanFirstBranch_spec
    (by omega) symmetricFactorBunchParlettAlpha A
  rw [hbranch] at hcase
  have hω : bunchKaufmanOmegaOne (by omega) A = 0 := hcase
  have hbound := bunchKaufmanOmegaOne_spec (by omega) A j
  rw [hω] at hbound
  simp [hj] at hbound
  have hcol : A j (firstIndex (by omega)) = 0 := hbound
  exact ⟨hcol, by rw [hA _ _, hcol]⟩

end ExactBunchKaufmanPivotTrace

/-- recursive existence.** Every finite symmetric matrix has
a structurally terminating trace whose branches are computed from the actual
active Schur complements. -/
theorem nonempty_exactBunchKaufmanTrace :
    ∀ {n : ℕ} (A : BunchKaufmanMatrix n),
      IsSymmetricFiniteMatrix A →
        Nonempty (ExactBunchKaufmanPivotTrace A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hA
      cases n with
      | zero => exact ⟨.nil A⟩
      | succ m =>
          cases hbranch : bunchKaufmanFirstBranch (by omega)
              symmetricFactorBunchParlettAlpha A with
          | noAction =>
              let S := bunchKaufmanNoActionTail A
              have hS : IsSymmetricFiniteMatrix S :=
                bunchKaufmanNoActionTail_symmetric A hA
              let tail : ExactBunchKaufmanPivotTrace S :=
                Classical.choice (ih m (by omega) S hS)
              exact ⟨.noAction A hA hbranch tail⟩
          | case1 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  let S := bunchKaufmanExactSchurOne A
                  have hS : IsSymmetricFiniteMatrix S :=
                    bunchKaufmanExactSchurOne_symmetric A hA
                  let tail : ExactBunchKaufmanPivotTrace S :=
                    Classical.choice (ih (k + 1) (by omega) S hS)
                  exact ⟨.case1 A hA hbranch tail⟩
          | case2 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  let S := bunchKaufmanExactSchurOne A
                  have hS : IsSymmetricFiniteMatrix S :=
                    bunchKaufmanExactSchurOne_symmetric A hA
                  let tail : ExactBunchKaufmanPivotTrace S :=
                    Classical.choice (ih (k + 1) (by omega) S hS)
                  exact ⟨.case2 A hA hbranch tail⟩
          | case3 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  let S := bunchKaufmanExactSchurOne A
                  have hS : IsSymmetricFiniteMatrix S :=
                    bunchKaufmanExactSchurOne_symmetric A hA
                  let tail : ExactBunchKaufmanPivotTrace S :=
                    Classical.choice (ih (k + 1) (by omega) S hS)
                  exact ⟨.case3 A hA hbranch tail⟩
          | case4 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  let S := bunchKaufmanExactSchurTwo A
                  have hS : IsSymmetricFiniteMatrix S :=
                    bunchKaufmanExactSchurTwo_symmetric A hA
                  let tail : ExactBunchKaufmanPivotTrace S :=
                    Classical.choice (ih k (by omega) S hS)
                  exact ⟨.case4 A hA hbranch tail⟩

/-- Canonical (choice-fixed) exact recursive execution. -/
noncomputable def exactBunchKaufmanTrace {n : ℕ}
    (A : BunchKaufmanMatrix n) (hA : IsSymmetricFiniteMatrix A) :
    ExactBunchKaufmanPivotTrace A :=
  Classical.choice (nonempty_exactBunchKaufmanTrace A hA)

/-- A stage-local certificate for the actual rounded two-step GEPP solve used
for a selected case-(4) pivot. -/
def SelectedTwoSolveCertificate (fp : FPModel) {n : ℕ}
    (hn : 0 < n) (A : BunchKaufmanMatrix n) : Prop :=
  ∀ z : Fin n → ℝ,
    ∃ ΔE : Fin 2 → Fin 2 → ℝ,
      twoByTwoPivotSolveStable fp.u 36
        (bunchKaufmanSelectedTwoBlock hn A) ΔE ∧
      ∀ p : Fin 2,
        ∑ q : Fin 2,
          (bunchKaufmanSelectedTwoBlock hn A p q + ΔE p q) *
            flSelectedTwoByTwoSolve fp hn A z q =
          z (Fin.cases (firstIndex hn)
            (fun _ => bunchKaufmanMaxRow hn A) p)

namespace ExactBunchKaufmanPivotTrace

/-- Honest rounded run domain for all selected two-by-two stages: only the
computed second GEPP pivot is required to be nonzero. -/
noncomputable def twoSolveRunDomain (fp : FPModel) : {n : ℕ} →
    {A : BunchKaufmanMatrix n} →
    ExactBunchKaufmanPivotTrace A → Prop
  | _, _, .nil _ => True
  | _, _, .noAction _ _ _ tail => tail.twoSolveRunDomain fp
  | _, _, .case1 _ _ _ tail => tail.twoSolveRunDomain fp
  | _, _, .case2 _ _ _ tail => tail.twoSolveRunDomain fp
  | _, _, .case3 _ _ _ tail => tail.twoSolveRunDomain fp
  | _, _, .case4 A _ _ tail =>
      flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0 ∧
        tail.twoSolveRunDomain fp

/-- Every case-(4) node in a trace carries the actual tridiagonal solve backward-error
certificate, recursively. -/
noncomputable def allSelectedTwoSolvesCertified (fp : FPModel) : {n : ℕ} →
    {A : BunchKaufmanMatrix n} →
    ExactBunchKaufmanPivotTrace A → Prop
  | _, _, .nil _ => True
  | _, _, .noAction _ _ _ tail => tail.allSelectedTwoSolvesCertified fp
  | _, _, .case1 _ _ _ tail => tail.allSelectedTwoSolvesCertified fp
  | _, _, .case2 _ _ _ tail => tail.allSelectedTwoSolvesCertified fp
  | _, _, .case3 _ _ _ tail => tail.allSelectedTwoSolvesCertified fp
  | _, _, .case4 A _ _ tail =>
      SelectedTwoSolveCertificate fp (by omega) A ∧
        tail.allSelectedTwoSolvesCertified fp

/-- recursive producer.** Under the
standard floating-point smallness assumptions and the genuine non-breakdown
domain, every two-by-two pivot selected anywhere in the actual recursive trace
has the locally produced componentwise perturbation certificate.  No schedule,
branch choice, solve residual, or perturbation conclusion is assumed. -/
theorem allSelectedTwoSolvesCertified_of_runDomain (fp : FPModel)
    (hval9 : gammaValid fp 9) (hsmall9 : (9 : ℝ) * fp.u ≤ 1 / 2) :
    ∀ {n : ℕ} {A : BunchKaufmanMatrix n}
      (trace : ExactBunchKaufmanPivotTrace A),
      trace.twoSolveRunDomain fp → trace.allSelectedTwoSolvesCertified fp := by
  intro n A trace
  induction trace with
  | nil => simp [twoSolveRunDomain, allSelectedTwoSolvesCertified]
  | noAction A hA hbranch tail ih =>
      simpa [twoSolveRunDomain, allSelectedTwoSolvesCertified] using ih
  | case1 A hA hbranch tail ih =>
      simpa [twoSolveRunDomain, allSelectedTwoSolvesCertified] using ih
  | case2 A hA hbranch tail ih =>
      simpa [twoSolveRunDomain, allSelectedTwoSolvesCertified] using ih
  | case3 A hA hbranch tail ih =>
      simpa [twoSolveRunDomain, allSelectedTwoSolvesCertified] using ih
  | case4 A hA hbranch tail ih =>
      intro hrun
      rcases hrun with ⟨hsecond, htail⟩
      refine ⟨?_, ih htail⟩
      intro z
      exact flSelectedTwoByTwoSolve_selected_tridiagonal fp hval9 hsmall9
        (by omega) A hA z hbranch hsecond

end ExactBunchKaufmanPivotTrace

end NumStability
