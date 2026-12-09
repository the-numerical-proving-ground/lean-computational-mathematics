import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.MixedPivot
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.ActualSelector
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Exact.Trace
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Rounded.Bridge
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting

/-!
# BunchKaufmanRoundedExecution

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# Literal rounded active-submatrix execution

This module is the rounded counterpart of
`BunchKaufmanExactTrace`.  The selector is run on the current stored
active matrix, the prescribed symmetric interchange is applied, and the next
selector sees the *rounded*, stored-symmetric Schur complement.  A case-(4)
node uses the two-step GEPP kernel with its solve backward-error bound.

The executor is total: if the computed second GEPP pivot is zero it records a
`case4Breakdown` node.  Thus successful completion is an observable property
of the produced execution, not a hidden premise in its construction.

Source, --219, and

-/

open scoped BigOperators

namespace NumStability

open SymmetricIndefiniteAnalysis.Mixed

abbrev RoundedBunchKaufmanMatrix (n : Nat) :=
  Fin n -> Fin n -> Real

/-! ## Rounded stage data -/

/-- The matrix after the exact symmetric interchange selected at the current
rounded active stage. -/
noncomputable def bunchKaufmanRoundedActive {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2)) :
    RoundedBunchKaufmanMatrix (n + 2) :=
  bunchKaufmanExactActive A

theorem bunchKaufmanRoundedActive_symmetric {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A) :
    IsSymmetricFiniteMatrix (bunchKaufmanRoundedActive A) :=
  bunchKaufmanExactActive_symmetric A hA

/-- The right-hand side used to compute one multiplier row at a selected
case-(4) stage.  If `p` is the selected permutation, this is the row of the
original active matrix indexed by `p (i+2)`.  Its entries at `first` and `r`
are precisely the two entries of the permuted trailing row. -/
noncomputable def bunchKaufmanTrailingRhs {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2)) (i : Fin n) :
    Fin (n + 2) -> Real :=
  fun j =>
    A (bunchKaufmanFirstPerm (by omega)
      symmetricFactorBunchParlettAlpha A i.succ.succ) j

/-- The actual rounded multiplier row at a selected case-(4) stage.  It is
computed by the same GEPP kernel as the source-facing tridiagonal solve backward-error
producer, rather than by the unrelated `flMixedMult2` explicit-inverse path. -/
noncomputable def bunchKaufmanFlMultTwo (fp : FPModel) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2)) (i : Fin n) :
    Fin 2 -> Real :=
  flSelectedTwoByTwoSolve fp (by omega) A
    (bunchKaufmanTrailingRhs A i)

/-- At a case-(4) node, the right-hand side passed to the selected solve is
exactly the corresponding trailing row of the symmetrically permuted active
matrix. -/
theorem bunchKaufmanTrailingRhs_eq_active {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (i : Fin n) (p : Fin 2) :
    bunchKaufmanTrailingRhs A i
        (Fin.cases (firstIndex (by omega))
          (fun _ => bunchKaufmanMaxRow (by omega) A) p) =
      bunchKaufmanRoundedActive A i.succ.succ (embedTwo n p) := by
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
  fin_cases p <;>
    simp [bunchKaufmanTrailingRhs,
      bunchKaufmanRoundedActive,
      bunchKaufmanExactActive,
      bunchKaufmanFirstPermutedMatrix,
      bunchKaufmanFirstPerm, hbranch,
      firstIndex, hswap0]
  all_goals rfl

/-- Local source expressed entirely in the current permuted
active coordinates. -/
theorem bunchKaufmanFlMultTwo_active_certificate
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (i : Fin n) :
    exists DeltaE : Fin 2 -> Fin 2 -> Real,
      (forall p q : Fin 2,
        |DeltaE p q| <= 36 * fp.u *
          |bunchKaufmanRoundedActive A
            (embedTwo n p) (embedTwo n q)|) /\
      forall p : Fin 2,
        (∑ q : Fin 2,
          (bunchKaufmanRoundedActive A
              (embedTwo n p) (embedTwo n q) + DeltaE p q) *
            bunchKaufmanFlMultTwo fp A i q) =
          bunchKaufmanRoundedActive A
            i.succ.succ (embedTwo n p) := by
  obtain ⟨DeltaE, hstable, heq⟩ :=
    flSelectedTwoByTwoSolve_selected_tridiagonal fp hval9 hsmall9
      (by omega) A hA (bunchKaufmanTrailingRhs A i)
      hbranch hsecond
  refine ⟨DeltaE, ?_, ?_⟩
  · intro p q
    change |DeltaE p q| <= 36 * fp.u *
      |bunchKaufmanExactActive A
        (embedTwo n p) (embedTwo n q)|
    rw [← bunchKaufmanSelectedTwoBlock_eq_activeLeading
      A hbranch p q]
    exact hstable p q
  · intro p
    change (∑ q : Fin 2,
        (bunchKaufmanExactActive A
            (embedTwo n p) (embedTwo n q) + DeltaE p q) *
          bunchKaufmanFlMultTwo fp A i q) =
      bunchKaufmanExactActive A i.succ.succ (embedTwo n p)
    have hrhs :=
      bunchKaufmanTrailingRhs_eq_active A hbranch i p
    change bunchKaufmanTrailingRhs A i
        (Fin.cases (firstIndex (by omega))
          (fun _ => bunchKaufmanMaxRow (by omega) A) p) =
      bunchKaufmanExactActive A i.succ.succ (embedTwo n p) at hrhs
    rw [← hrhs]
    have hlead := bunchKaufmanSelectedTwoBlock_eq_activeLeading
      A hbranch
    simp_rw [← hlead]
    simpa [bunchKaufmanFlMultTwo] using heq p

/-- Corrected local absolute coupling in active coordinates.  The factor
`1 + 36u` is the one forced by the equation; coefficient one is false. -/
theorem bunchKaufmanFlMultTwo_active_abs_coupling
    (fp : FPModel) (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2))
    (hA : IsSymmetricFiniteMatrix A)
    (hbranch : bunchKaufmanFirstBranch (by omega)
      symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
    (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
    (i j : Fin n) :
    (∑ p : Fin 2,
        |bunchKaufmanFlMultTwo fp A i p| *
          |bunchKaufmanRoundedActive A
            j.succ.succ (embedTwo n p)|) <=
      (1 + 36 * fp.u) *
        (∑ p : Fin 2, ∑ q : Fin 2,
          |bunchKaufmanFlMultTwo fp A i p| *
            |bunchKaufmanRoundedActive A
              (embedTwo n p) (embedTwo n q)| *
            |bunchKaufmanFlMultTwo fp A j q|) := by
  obtain ⟨DeltaE, hstable, heq⟩ :=
    bunchKaufmanFlMultTwo_active_certificate
      fp hval9 hsmall9 A hA hbranch hsecond j
  simpa [twoByTwoAbsBilinear] using
    (twoByTwoPivotSolveStable_abs_coupling
      fp.u 36
      (fun p q => bunchKaufmanRoundedActive A
        (embedTwo n p) (embedTwo n q))
      DeltaE
      (bunchKaufmanFlMultTwo fp A i)
      (bunchKaufmanFlMultTwo fp A j)
      (fun p => bunchKaufmanRoundedActive A
        j.succ.succ (embedTwo n p)) hstable heq)

/-- Raw rounded two-by-two Schur update. -/
noncomputable def bunchKaufmanRawSchurTwo (fp : FPModel) {n : Nat}
    (A : RoundedBunchKaufmanMatrix (n + 2)) :
    RoundedBunchKaufmanMatrix n :=
  let B := bunchKaufmanRoundedActive A
  fun i j =>
    fp.fl_sub (B i.succ.succ j.succ.succ)
      (fp.fl_add
        (fp.fl_mul (bunchKaufmanFlMultTwo fp A i 0)
          (B j.succ.succ 0))
        (fp.fl_mul (bunchKaufmanFlMultTwo fp A i 1)
          (B j.succ.succ (Fin.succ 0))))

/-- Stored-symmetric rounded two-by-two Schur complement.  The implementation
computes one triangle and copies it to the other, matching a symmetric-storage
block-LDLT implementation and ensuring that the next selector
really receives a symmetric matrix. -/
noncomputable def bunchKaufmanRoundedSchurTwo (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2)) :
    RoundedBunchKaufmanMatrix n :=
  fun i j =>
    if i.val <= j.val then
      bunchKaufmanRawSchurTwo fp A i j
    else
      bunchKaufmanRawSchurTwo fp A j i

theorem bunchKaufmanRoundedSchurTwo_symmetric (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2)) :
    IsSymmetricFiniteMatrix
      (bunchKaufmanRoundedSchurTwo fp A) := by
  intro i j
  classical
  unfold bunchKaufmanRoundedSchurTwo
  by_cases hij : i.val <= j.val
  · by_cases hji : j.val <= i.val
    · have : i = j := Fin.ext (Nat.le_antisymm hij hji)
      subst j
      simp
    · simp [hij, hji]
  · have hji : j.val <= i.val := (Nat.le_total j.val i.val).resolve_right hij
    simp [hij, hji]

/-- Stored-symmetric rounded one-by-one Schur complement after the selected
symmetric interchange. -/
noncomputable def bunchKaufmanRoundedSchurOne (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2)) :
    RoundedBunchKaufmanMatrix (n + 1) :=
  flStoredSymSchurCompl (n + 1) fp
    (bunchKaufmanRoundedActive A)

theorem bunchKaufmanRoundedSchurOne_symmetric (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2)) :
    IsSymmetricFiniteMatrix
      (bunchKaufmanRoundedSchurOne fp A) :=
  flStoredSymSchurCompl_symm (n + 1) fp
    (bunchKaufmanRoundedActive A)

/-! ## Total execution, including honest breakdown -/

/-- A literal rounded execution. Every successful constructor
stores the equality to the branch computed from the current rounded active
matrix.  `case4Breakdown` is terminal and records exactly the failed computed
GEPP pivot test. -/
inductive RoundedBunchKaufmanPivotExecution (fp : FPModel) :
    {n : Nat} -> (A : RoundedBunchKaufmanMatrix n) -> Type
  | nil (A : RoundedBunchKaufmanMatrix 0) :
      RoundedBunchKaufmanPivotExecution fp A
  | noAction {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 1))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.noAction)
      (tail : RoundedBunchKaufmanPivotExecution fp
        (bunchKaufmanNoActionTail A)) :
      RoundedBunchKaufmanPivotExecution fp A
  | case1 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case1)
      (tail : RoundedBunchKaufmanPivotExecution fp
        (bunchKaufmanRoundedSchurOne fp A)) :
      RoundedBunchKaufmanPivotExecution fp A
  | case2 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case2)
      (tail : RoundedBunchKaufmanPivotExecution fp
        (bunchKaufmanRoundedSchurOne fp A)) :
      RoundedBunchKaufmanPivotExecution fp A
  | case3 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case3)
      (tail : RoundedBunchKaufmanPivotExecution fp
        (bunchKaufmanRoundedSchurOne fp A)) :
      RoundedBunchKaufmanPivotExecution fp A
  | case4 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
      (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A ≠ 0)
      (tail : RoundedBunchKaufmanPivotExecution fp
        (bunchKaufmanRoundedSchurTwo fp A)) :
      RoundedBunchKaufmanPivotExecution fp A
  | case4Breakdown {n : Nat}
      (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA : IsSymmetricFiniteMatrix A)
      (hbranch : bunchKaufmanFirstBranch (by omega)
        symmetricFactorBunchParlettAlpha A = BunchKaufmanCase.case4)
      (hsecond : flSelectedTwoByTwoSecondPivot fp (by omega) A = 0) :
      RoundedBunchKaufmanPivotExecution fp A

namespace RoundedBunchKaufmanPivotExecution

/-- Successful completion excludes precisely the explicit computed-pivot
breakdown constructor. -/
def Completed : {n : Nat} -> {A : RoundedBunchKaufmanMatrix n} ->
    RoundedBunchKaufmanPivotExecution fp A -> Prop
  | _, _, .nil _ => True
  | _, _, .noAction _ _ _ tail => tail.Completed
  | _, _, .case1 _ _ _ tail => tail.Completed
  | _, _, .case2 _ _ _ tail => tail.Completed
  | _, _, .case3 _ _ _ tail => tail.Completed
  | _, _, .case4 _ _ _ _ tail => tail.Completed
  | _, _, .case4Breakdown _ _ _ _ => False

/-- Block widths consumed before completion or breakdown. -/
noncomputable def widths : {n : Nat} ->
    {A : RoundedBunchKaufmanMatrix n} ->
    RoundedBunchKaufmanPivotExecution fp A -> List Nat
  | _, _, .nil _ => []
  | _, _, .noAction _ _ _ tail => 1 :: tail.widths
  | _, _, .case1 _ _ _ tail => 1 :: tail.widths
  | _, _, .case2 _ _ _ tail => 1 :: tail.widths
  | _, _, .case3 _ _ _ tail => 1 :: tail.widths
  | _, _, .case4 _ _ _ _ tail => 2 :: tail.widths
  | _, _, .case4Breakdown _ _ _ _ => []

/-- A completed rounded execution consumes exactly the input dimension. -/
theorem widths_sum_of_completed : {n : Nat} ->
    {A : RoundedBunchKaufmanMatrix n} ->
    (exec : RoundedBunchKaufmanPivotExecution fp A) ->
    exec.Completed -> exec.widths.sum = n
  | _, _, .nil _ => by simp [Completed, widths]
  | _, _, .noAction _ _ _ tail => by
      intro ht
      simp [widths, widths_sum_of_completed tail ht]
      omega
  | _, _, .case1 _ _ _ tail => by
      intro ht
      simp [widths, widths_sum_of_completed tail ht]
      omega
  | _, _, .case2 _ _ _ tail => by
      intro ht
      simp [widths, widths_sum_of_completed tail ht]
      omega
  | _, _, .case3 _ _ _ tail => by
      intro ht
      simp [widths, widths_sum_of_completed tail ht]
      omega
  | _, _, .case4 _ _ _ _ tail => by
      intro ht
      simp [widths, widths_sum_of_completed tail ht]
      omega
  | _, _, .case4Breakdown _ _ _ _ => by
      intro h
      exact False.elim h

/-- Every matrix carried at a node is symmetric. -/
theorem symmetric : {n : Nat} ->
    {A : RoundedBunchKaufmanMatrix n} ->
    RoundedBunchKaufmanPivotExecution fp A -> IsSymmetricFiniteMatrix A
  | _, _, .nil A => by intro i; exact Fin.elim0 i
  | _, _, .noAction _ hA _ _ => hA
  | _, _, .case1 _ hA _ _ => hA
  | _, _, .case2 _ hA _ _ => hA
  | _, _, .case3 _ hA _ _ => hA
  | _, _, .case4 _ hA _ _ _ => hA
  | _, _, .case4Breakdown _ hA _ _ => hA

/-- Every successful case-(4) node carries the actual tridiagonal solve backward-error
componentwise perturbation certificate for every computed multiplier row. -/
inductive AllTwoSolveCertificates (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) :
    {n : Nat} -> {A : RoundedBunchKaufmanMatrix n} ->
      RoundedBunchKaufmanPivotExecution fp A -> Prop
  | nil (A : RoundedBunchKaufmanMatrix 0) :
      AllTwoSolveCertificates hval9 hsmall9 (.nil A)
  | noAction {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 1))
      (hA) (hbranch) (tail) :
      AllTwoSolveCertificates hval9 hsmall9 tail ->
      AllTwoSolveCertificates hval9 hsmall9 (.noAction A hA hbranch tail)
  | case1 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA) (hbranch) (tail) :
      AllTwoSolveCertificates hval9 hsmall9 tail ->
      AllTwoSolveCertificates hval9 hsmall9 (.case1 A hA hbranch tail)
  | case2 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA) (hbranch) (tail) :
      AllTwoSolveCertificates hval9 hsmall9 tail ->
      AllTwoSolveCertificates hval9 hsmall9 (.case2 A hA hbranch tail)
  | case3 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA) (hbranch) (tail) :
      AllTwoSolveCertificates hval9 hsmall9 tail ->
      AllTwoSolveCertificates hval9 hsmall9 (.case3 A hA hbranch tail)
  | case4 {n : Nat} (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA) (hbranch) (hsecond) (tail)
      (hlocal : forall i : Fin n,
        exists DeltaE : Fin 2 -> Fin 2 -> Real,
          twoByTwoPivotSolveStable fp.u 36
            (bunchKaufmanSelectedTwoBlock (by omega) A) DeltaE /\
          forall p : Fin 2,
            (∑ q : Fin 2,
              (bunchKaufmanSelectedTwoBlock (by omega) A p q +
                DeltaE p q) *
                bunchKaufmanFlMultTwo fp A i q) =
              bunchKaufmanTrailingRhs A i
                (Fin.cases (firstIndex (by omega))
                  (fun _ => bunchKaufmanMaxRow (by omega) A) p)) :
      AllTwoSolveCertificates hval9 hsmall9 tail ->
      AllTwoSolveCertificates hval9 hsmall9
        (.case4 A hA hbranch hsecond tail)
  | case4Breakdown {n : Nat}
      (A : RoundedBunchKaufmanMatrix (n + 2))
      (hA) (hbranch) (hsecond) :
      AllTwoSolveCertificates hval9 hsmall9
        (.case4Breakdown A hA hbranch hsecond)

/-- The tridiagonal solve backward-error certificates are produced from the literal GEPP run;
they are not hypotheses of successful completion. -/
theorem allTwoSolveCertificates (hval9 : gammaValid fp 9)
    (hsmall9 : (9 : Real) * fp.u <= 1 / 2) :
    forall {n : Nat} {A : RoundedBunchKaufmanMatrix n}
      (exec : RoundedBunchKaufmanPivotExecution fp A),
      exec.AllTwoSolveCertificates hval9 hsmall9 := by
  intro n A exec
  induction exec with
  | nil A => exact .nil A
  | noAction A hA hbranch tail ih => exact .noAction A hA hbranch tail ih
  | case1 A hA hbranch tail ih => exact .case1 A hA hbranch tail ih
  | case2 A hA hbranch tail ih => exact .case2 A hA hbranch tail ih
  | case3 A hA hbranch tail ih => exact .case3 A hA hbranch tail ih
  | case4 A hA hbranch hsecond tail ih =>
      exact .case4 A hA hbranch hsecond tail (fun i =>
        flSelectedTwoByTwoSolve_selected_tridiagonal fp hval9 hsmall9
          (by omega) A hA (bunchKaufmanTrailingRhs A i)
          hbranch hsecond) ih
  | case4Breakdown A hA hbranch hsecond =>
      exact .case4Breakdown A hA hbranch hsecond

end RoundedBunchKaufmanPivotExecution

/-! ## Canonical total producer -/

/-- Every finite symmetric input has a total rounded execution.  The result
either completes or contains a concrete `case4Breakdown` witness. -/
theorem nonempty_roundedBunchKaufmanExecution (fp : FPModel) :
    forall {n : Nat} (A : RoundedBunchKaufmanMatrix n),
      IsSymmetricFiniteMatrix A ->
        Nonempty (RoundedBunchKaufmanPivotExecution fp A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hA
      cases n with
      | zero => exact Nonempty.intro (.nil A)
      | succ m =>
          cases hbranch : bunchKaufmanFirstBranch (by omega)
              symmetricFactorBunchParlettAlpha A with
          | noAction =>
              let S := bunchKaufmanNoActionTail A
              have hS : IsSymmetricFiniteMatrix S :=
                bunchKaufmanNoActionTail_symmetric A hA
              let tail : RoundedBunchKaufmanPivotExecution fp S :=
                Classical.choice (ih m (by omega) S hS)
              exact Nonempty.intro (.noAction A hA hbranch tail)
          | case1 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  let S := bunchKaufmanRoundedSchurOne fp A
                  have hS : IsSymmetricFiniteMatrix S :=
                    bunchKaufmanRoundedSchurOne_symmetric fp A
                  let tail : RoundedBunchKaufmanPivotExecution fp S :=
                    Classical.choice (ih (k + 1) (by omega) S hS)
                  exact Nonempty.intro (.case1 A hA hbranch tail)
          | case2 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  let S := bunchKaufmanRoundedSchurOne fp A
                  have hS : IsSymmetricFiniteMatrix S :=
                    bunchKaufmanRoundedSchurOne_symmetric fp A
                  let tail : RoundedBunchKaufmanPivotExecution fp S :=
                    Classical.choice (ih (k + 1) (by omega) S hS)
                  exact Nonempty.intro (.case2 A hA hbranch tail)
          | case3 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  let S := bunchKaufmanRoundedSchurOne fp A
                  have hS : IsSymmetricFiniteMatrix S :=
                    bunchKaufmanRoundedSchurOne_symmetric fp A
                  let tail : RoundedBunchKaufmanPivotExecution fp S :=
                    Classical.choice (ih (k + 1) (by omega) S hS)
                  exact Nonempty.intro (.case3 A hA hbranch tail)
          | case4 =>
              cases m with
              | zero =>
                  have hnone := bunchKaufmanFirstBranch_finOne A
                  rw [hnone] at hbranch
                  contradiction
              | succ k =>
                  by_cases hsecond :
                      flSelectedTwoByTwoSecondPivot fp (by omega) A = 0
                  · exact Nonempty.intro
                      (.case4Breakdown A hA hbranch hsecond)
                  · let S := bunchKaufmanRoundedSchurTwo fp A
                    have hS : IsSymmetricFiniteMatrix S :=
                      bunchKaufmanRoundedSchurTwo_symmetric fp A
                    let tail : RoundedBunchKaufmanPivotExecution fp S :=
                      Classical.choice (ih k (by omega) S hS)
                    exact Nonempty.intro (.case4 A hA hbranch hsecond tail)

/-- Canonical choice-fixed total rounded execution. -/
noncomputable def roundedBunchKaufmanExecution (fp : FPModel)
    {n : Nat} (A : RoundedBunchKaufmanMatrix n)
    (hA : IsSymmetricFiniteMatrix A) :
    RoundedBunchKaufmanPivotExecution fp A :=
  Classical.choice (nonempty_roundedBunchKaufmanExecution fp A hA)

end NumStability
