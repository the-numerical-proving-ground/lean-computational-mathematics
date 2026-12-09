import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.ActualSelector
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Exact.Trace
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Rounded.Closure
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Rounded.Execution
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.CompletePivoting
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting

/-!
# BunchKaufmanRoundedFactors

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# Flat factors for the rounded execution

This file flattens the stagewise symmetric interchanges and block eliminations
of `RoundedBunchKaufmanPivotExecution` into one global permutation and named
finite matrices `Lhat,Dhat`.  Later stages permute only the current trailing
indices; the lift operations below make that invariant explicit.
-/

open scoped BigOperators

namespace NumStability

open SymmetricIndefiniteAnalysis.Mixed

/-! ## Lifting trailing permutations -/

/-- Fix the leading index and lift a permutation of the trailing indices. -/
def liftPermOne {n : Nat} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  invFun := Fin.cases 0 (fun i => (e.symm i).succ)
  left_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp

@[simp] theorem liftPermOne_zero {n : Nat}
    (e : Equiv.Perm (Fin n)) : liftPermOne e 0 = 0 := rfl

@[simp] theorem liftPermOne_succ {n : Nat}
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermOne e i.succ = (e i).succ := rfl

/-- Fix the two leading indices and lift a permutation of the trailing
indices. -/
def liftPermTwo {n : Nat} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 2)) where
  toFun := fun I =>
    Fin.cases 0
      (fun K => Fin.cases (Fin.succ 0) (fun i => (e i).succ.succ) K) I
  invFun := fun I =>
    Fin.cases 0
      (fun K => Fin.cases (Fin.succ 0) (fun i => (e.symm i).succ.succ) K) I
  left_inv := by
    intro I
    refine Fin.cases ?_ (fun K => ?_) I
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) K
      · rfl
      · simp
  right_inv := by
    intro I
    refine Fin.cases ?_ (fun K => ?_) I
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) K
      · rfl
      · simp

@[simp] theorem liftPermTwo_zero {n : Nat}
    (e : Equiv.Perm (Fin n)) : liftPermTwo e 0 = 0 := rfl

theorem liftPermTwo_one {n : Nat}
    (e : Equiv.Perm (Fin n)) :
    liftPermTwo e (Fin.succ 0) = Fin.succ 0 := rfl

@[simp] theorem liftPermTwo_succ_succ {n : Nat}
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermTwo e i.succ.succ = (e i).succ.succ := rfl

namespace RoundedBunchKaufmanPivotExecution

/-! ## Global permutation and named flat factors -/

/-- Global permutation from final pivot order to the original input order.
The convention is `A (perm i) (perm j)` for the globally permuted input. -/
noncomputable def permutation : {n : Nat} ->
    {A : RoundedBunchKaufmanMatrix n} ->
    RoundedBunchKaufmanPivotExecution fp A -> Equiv.Perm (Fin n)
  | _, _, .nil _ => Equiv.refl _
  | _, _, .noAction _ _ _ tail =>
      liftPermOne tail.permutation
  | _, _, .case1 A _ _ tail =>
      (liftPermOne tail.permutation).trans
        (bunchKaufmanFirstPerm (by omega)
          symmetricFactorBunchParlettAlpha A)
  | _, _, .case2 A _ _ tail =>
      (liftPermOne tail.permutation).trans
        (bunchKaufmanFirstPerm (by omega)
          symmetricFactorBunchParlettAlpha A)
  | _, _, .case3 A _ _ tail =>
      (liftPermOne tail.permutation).trans
        (bunchKaufmanFirstPerm (by omega)
          symmetricFactorBunchParlettAlpha A)
  | _, _, .case4 A _ _ _ tail =>
      (liftPermTwo tail.permutation).trans
        (bunchKaufmanFirstPerm (by omega)
          symmetricFactorBunchParlettAlpha A)
  | _, _, .case4Breakdown A _ _ _ =>
      bunchKaufmanFirstPerm (by omega)
        symmetricFactorBunchParlettAlpha A

/-- Flat unit-lower block factor in final pivot order.  A tail permutation
reorders the current multiplier rows before the tail factor is embedded. -/
noncomputable def flatL : {n : Nat} ->
    {A : RoundedBunchKaufmanMatrix n} ->
    (exec : RoundedBunchKaufmanPivotExecution fp A) ->
      Fin n -> Fin n -> Real
  | _, _, .nil _ => fun I _ => Fin.elim0 I
  | _, _, .noAction _ _ _ tail => fun I J =>
      Fin.cases (Fin.cases 1 (fun _ => 0) J)
        (fun i => Fin.cases 0 (fun j => tail.flatL i j) J) I
  | _, _, .case1 A _ _ tail => fun I J =>
      let B := bunchKaufmanRoundedActive A
      let tau := tail.permutation
      Fin.cases (Fin.cases 1 (fun _ => 0) J)
        (fun i => Fin.cases
          (fp.fl_div (B (tau i).succ 0) (B 0 0))
          (fun j => tail.flatL i j) J) I
  | _, _, .case2 A _ _ tail => fun I J =>
      let B := bunchKaufmanRoundedActive A
      let tau := tail.permutation
      Fin.cases (Fin.cases 1 (fun _ => 0) J)
        (fun i => Fin.cases
          (fp.fl_div (B (tau i).succ 0) (B 0 0))
          (fun j => tail.flatL i j) J) I
  | _, _, .case3 A _ _ tail => fun I J =>
      let B := bunchKaufmanRoundedActive A
      let tau := tail.permutation
      Fin.cases (Fin.cases 1 (fun _ => 0) J)
        (fun i => Fin.cases
          (fp.fl_div (B (tau i).succ 0) (B 0 0))
          (fun j => tail.flatL i j) J) I
  | _, _, .case4 A _ _ _ tail => fun I J =>
      let tau := tail.permutation
      Fin.cases
        (Fin.cases 1 (fun K => Fin.cases 0 (fun _ => 0) K) J)
        (fun K => Fin.cases
          (Fin.cases 0 (fun L => Fin.cases 1 (fun _ => 0) L) J)
          (fun i => Fin.cases
            (bunchKaufmanFlMultTwo fp A (tau i) 0)
            (fun L => Fin.cases
              (bunchKaufmanFlMultTwo fp A (tau i) 1)
              (fun j => tail.flatL i j) L) J) K) I
  | _, _, .case4Breakdown _ _ _ _ => fun I J => if I = J then 1 else 0

/-- Flat block-diagonal factor in final pivot order. -/
noncomputable def flatD : {n : Nat} ->
    {A : RoundedBunchKaufmanMatrix n} ->
    (exec : RoundedBunchKaufmanPivotExecution fp A) ->
      Fin n -> Fin n -> Real
  | _, _, .nil _ => fun I _ => Fin.elim0 I
  | _, _, .noAction A _ _ tail => fun I J =>
      Fin.cases (Fin.cases (A 0 0) (fun _ => 0) J)
        (fun i => Fin.cases 0 (fun j => tail.flatD i j) J) I
  | _, _, .case1 A _ _ tail => fun I J =>
      let B := bunchKaufmanRoundedActive A
      Fin.cases (Fin.cases (B 0 0) (fun _ => 0) J)
        (fun i => Fin.cases 0 (fun j => tail.flatD i j) J) I
  | _, _, .case2 A _ _ tail => fun I J =>
      let B := bunchKaufmanRoundedActive A
      Fin.cases (Fin.cases (B 0 0) (fun _ => 0) J)
        (fun i => Fin.cases 0 (fun j => tail.flatD i j) J) I
  | _, _, .case3 A _ _ tail => fun I J =>
      let B := bunchKaufmanRoundedActive A
      Fin.cases (Fin.cases (B 0 0) (fun _ => 0) J)
        (fun i => Fin.cases 0 (fun j => tail.flatD i j) J) I
  | _, _, .case4 A _ _ _ tail => fun I J =>
      let B := bunchKaufmanRoundedActive A
      Fin.cases
        (Fin.cases (B 0 0)
          (fun K => Fin.cases (B 0 (Fin.succ 0)) (fun _ => 0) K) J)
        (fun K => Fin.cases
          (Fin.cases (B (Fin.succ 0) 0)
            (fun L => Fin.cases (B (Fin.succ 0) (Fin.succ 0))
              (fun _ => 0) L) J)
          (fun i => Fin.cases 0
            (fun L => Fin.cases 0 (fun j => tail.flatD i j) L) J) K) I
  | _, _, .case4Breakdown A _ _ _ => fun I J =>
      bunchKaufmanRoundedActive A I J

/-- The exact flat product `Lhat Dhat Lhat^T`. -/
noncomputable def flatProduct {n : Nat}
    {A : RoundedBunchKaufmanMatrix n}
    (exec : RoundedBunchKaufmanPivotExecution fp A) :
    Fin n -> Fin n -> Real :=
  fun i j => ∑ k₁, ∑ k₂,
    exec.flatL i k₁ * exec.flatD k₁ k₂ * exec.flatL j k₂

/-- The absolute product `|Lhat| |Dhat| |Lhat^T|` the local result. -/
noncomputable def flatAbsProduct {n : Nat}
    {A : RoundedBunchKaufmanMatrix n}
    (exec : RoundedBunchKaufmanPivotExecution fp A) :
    Fin n -> Fin n -> Real :=
  bunchKaufmanProductEntry n exec.flatL exec.flatD

/-- Original input in the final global pivot order. -/
noncomputable def permutedInput {n : Nat}
    {A : RoundedBunchKaufmanMatrix n}
    (exec : RoundedBunchKaufmanPivotExecution fp A) :
    Fin n -> Fin n -> Real :=
  fun i j => A (exec.permutation i) (exec.permutation j)

end RoundedBunchKaufmanPivotExecution

end NumStability
