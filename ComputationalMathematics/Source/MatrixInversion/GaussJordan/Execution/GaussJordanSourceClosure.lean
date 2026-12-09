import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LinearSystems.GaussJordan.ErrorAnalysis.GaussJordan
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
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
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Accumulation.GaussJordanAccumulation
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Pivoting.GaussJordanPivoting
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanQConstruction
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanStep

/-!
# Execution GaussJordanSourceClosure

Canonical destination for material split out of
`NumStability.Algorithms.Ch14GaussJordanSourceClosure` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Finset BigOperators
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- A vector satisfies every equation represented by a mutable GJE state. -/
def stateSatisfies {n : Nat} (s : GJEState n) (x : Fin n -> Real) : Prop :=
  forall i : Fin n, matMulVec n s.matrix x i = s.rhs i

/-- Two GJE states have exactly the same solution set. -/
def sameSolutions {n : Nat} (s t : GJEState n) : Prop :=
  forall x : Fin n -> Real, stateSatisfies s x <-> stateSatisfies t x

/-- The intermediate state 's tail-row and RHS swaps. -/
noncomputable def tailPivotState {n : Nat} (s : GJEState n) (k : Fin n) :
    GJEState n where
  matrix := tailPivotMatrix s k
  rhs := tailPivotRhs s k

/-- On a state reduced through the columns before `k`, the source's tail-only
    row swap has the same matrix rows as the corresponding full row swap. -/
theorem tailPivotMatrix_eq_permuted_of_reduced {n : Nat}
    (s : GJEState n) (k i j : Fin n)
    (hred : fullReducedUpTo k.val s) :
    tailPivotMatrix s k i j =
      s.matrix (Equiv.swap k (matrixInversePivotRow s.matrix k) i) j := by
  let r := matrixInversePivotRow s.matrix k
  have hkr : k <= r := pivotRow_ge s.matrix k
  by_cases hkj : k <= j
  · simp [tailPivotMatrix, tailSwapRows, hkj]
  · have hjk : j.val < k.val := by
      simpa [Fin.not_le] using hkj
    rw [tailPivotMatrix_before s k i j (by exact hjk)]
    by_cases hik : k <= i
    · have hswap : k <= Equiv.swap k r i := swap_ge hkr hik
      have hij : i ≠ j := by
        intro h
        subst i
        omega
      have hsj : Equiv.swap k r i ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        omega
      rw [hred j hjk i hij, hred j hjk (Equiv.swap k r i) hsj]
    · have hiklt : i < k := lt_of_not_ge hik
      have hikne : i ≠ k := ne_of_lt hiklt
      have hirne : i ≠ r := by
        intro h
        subst i
        exact (not_le_of_gt hiklt) hkr
      rw [Equiv.swap_apply_of_ne_of_ne hikne hirne]

/-- The simultaneous source swaps preserve the represented system exactly. -/
theorem tailPivotState_sameSolutions {n : Nat}
    (s : GJEState n) (k : Fin n)
    (hred : fullReducedUpTo k.val s) :
    sameSolutions s (tailPivotState s k) := by
  intro x
  let sigma := Equiv.swap k (matrixInversePivotRow s.matrix k)
  have hrow : forall i j : Fin n,
      (tailPivotState s k).matrix i j = s.matrix (sigma i) j := by
    intro i j
    exact tailPivotMatrix_eq_permuted_of_reduced s k i j hred
  have hrhs : forall i : Fin n,
      (tailPivotState s k).rhs i = s.rhs (sigma i) := by
    intro i
    rfl
  constructor
  · intro hs i
    change (forall a : Fin n, matMulVec n s.matrix x a = s.rhs a) at hs
    unfold matMulVec
    simp_rw [hrow i]
    rw [hrhs i]
    simpa [matMulVec] using hs (sigma i)
  · intro ht i
    change (forall a : Fin n,
      matMulVec n (tailPivotState s k).matrix x a =
        (tailPivotState s k).rhs a) at ht
    have h := ht (sigma.symm i)
    change matMulVec n (tailPivotState s k).matrix x (sigma.symm i) =
      (tailPivotState s k).rhs (sigma.symm i) at h
    unfold matMulVec at h
    simp_rw [hrow (sigma.symm i)] at h
    rw [hrhs (sigma.symm i)] at h
    simpa [matMulVec, sigma] using h

/-- The elimination part of a successful step is reversible,
    hence preserves the complete solution set of the pivoted state. -/
theorem fullStep_sameSolutions_tailPivot {n : Nat}
    (s : GJEState n) (k : Fin n)
    (hred : fullReducedUpTo k.val s) :
    sameSolutions (tailPivotState s k) (fullStep s k) := by
  intro x
  let p := tailPivotState s k
  let m : Fin n -> Real := fullMultiplier s k
  have hmatPivot : forall j : Fin n,
      (fullStep s k).matrix k j = p.matrix k j := by
    intro j
    simp [fullStep, p, tailPivotState]
  have hrhsPivot : (fullStep s k).rhs k = p.rhs k := by
    simp [fullStep, p, tailPivotState]
  have hmatOff : forall i : Fin n, i ≠ k -> forall j : Fin n,
      (fullStep s k).matrix i j = p.matrix i j - m i * p.matrix k j := by
    intro i hik j
    by_cases hkj : k <= j
    · simp [fullStep, hik, hkj, p, m, tailPivotState]
    · have hjk : j < k := lt_of_not_ge hkj
      have hpkj : tailPivotMatrix s k k j = 0 := by
        rw [tailPivotMatrix_before s k k j hjk]
        exact hred j hjk k (ne_of_gt hjk)
      simp [fullStep, hik, hkj, p, m, tailPivotState, hpkj]
  have hrhsOff : forall i : Fin n, i ≠ k ->
      (fullStep s k).rhs i = p.rhs i - m i * p.rhs k := by
    intro i hik
    simp [fullStep, hik, p, m, tailPivotState]
  constructor
  · intro hp
    change (forall a : Fin n, matMulVec n p.matrix x a = p.rhs a) at hp
    change forall a : Fin n,
      matMulVec n (fullStep s k).matrix x a = (fullStep s k).rhs a
    intro i
    by_cases hik : i = k
    · subst i
      unfold matMulVec
      simp_rw [hmatPivot]
      rw [hrhsPivot]
      simpa [matMulVec] using hp k
    · unfold matMulVec
      simp_rw [hmatOff i hik]
      rw [hrhsOff i hik]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      simpa [matMulVec] using
        congrArg₂ (fun a b : Real => a - m i * b) (hp i) (hp k)
  · intro hstep
    change (forall a : Fin n,
      matMulVec n (fullStep s k).matrix x a =
        (fullStep s k).rhs a) at hstep
    change forall a : Fin n, matMulVec n p.matrix x a = p.rhs a
    intro i
    by_cases hik : i = k
    · subst i
      have h := hstep k
      unfold matMulVec at h
      simp_rw [hmatPivot] at h
      rw [hrhsPivot] at h
      simpa [matMulVec] using h
    · have hi := hstep i
      have hk := hstep k
      unfold matMulVec at hi hk
      simp_rw [hmatOff i hik] at hi
      rw [hrhsOff i hik] at hi
      simp_rw [hmatPivot] at hk
      rw [hrhsPivot] at hk
      unfold matMulVec
      simp_rw [sub_mul] at hi
      rw [Finset.sum_sub_distrib] at hi
      simp_rw [mul_assoc] at hi
      rw [← Finset.mul_sum] at hi
      rw [hk] at hi
      linarith

/-- One complete successful loop body preserves the original linear system. -/
theorem fullStep_sameSolutions {n : Nat}
    (s : GJEState n) (k : Fin n)
    (hred : fullReducedUpTo k.val s) :
    sameSolutions s (fullStep s k) := by
  intro x
  exact (tailPivotState_sameSolutions s k hred x).trans
    (fullStep_sameSolutions_tailPivot s k hred x)

/-- Every successful prefix of the literal loop represents the original
    system, in both directions. -/
theorem fullReduce_sameSolutions {n : Nat} (s : GJEState n)
    (hpiv : forall t : Nat, forall ht : t < n,
      tailPivotMatrix (fullReduce s t) ⟨t, ht⟩ ⟨t, ht⟩ ⟨t, ht⟩ ≠ 0) :
    forall t : Nat, sameSolutions s (fullReduce s t) := by
  intro t
  induction t with
  | zero =>
      intro x
      simp [fullReduce]
  | succ t ih =>
      by_cases ht : t < n
      · have hstep : fullReduce s (t + 1) =
            fullStep (fullReduce s t) ⟨t, ht⟩ := by
          simp [fullReduce, ht]
        rw [hstep]
        intro x
        exact (ih x).trans
          (fullStep_sameSolutions (fullReduce s t) ⟨t, ht⟩
            (fullReduce_ReducedUpTo s hpiv t) x)
      · have hstep : fullReduce s (t + 1) = fullReduce s t := by
          simp [fullReduce, ht]
        rw [hstep]
        exact ih

/-- Once a column has been processed, later literal loop steps leave it
    exactly unchanged. -/
theorem fullReduce_processed_column_stable {n : Nat}
    (s : GJEState n) (start steps : Nat) (i j : Fin n)
    (hj : j.val < start) :
    (fullReduce s (start + steps)).matrix i j =
      (fullReduce s start).matrix i j := by
  induction steps with
  | zero => simp
  | succ steps ih =>
      have hsum : start + (steps + 1) = (start + steps) + 1 := by omega
      rw [hsum]
      by_cases ht : start + steps < n
      · have hjk : j < (⟨start + steps, ht⟩ : Fin n) := by
          change j.val < start + steps
          omega
        calc
          (fullReduce s ((start + steps) + 1)).matrix i j =
              (fullStep (fullReduce s (start + steps))
                ⟨start + steps, ht⟩).matrix i j := by
                  simp [fullReduce, ht]
          _ = (fullReduce s (start + steps)).matrix i j :=
                fullStep_matrix_before
                  (fullReduce s (start + steps)) ⟨start + steps, ht⟩ i j hjk
          _ = (fullReduce s start).matrix i j := ih
      · calc
          (fullReduce s ((start + steps) + 1)).matrix i j =
              (fullReduce s (start + steps)).matrix i j := by
                simp [fullReduce, ht]
          _ = (fullReduce s start).matrix i j := ih

/-- At its own iteration, the diagonal entry is the selected nonzero pivot. -/
theorem fullReduce_diag_after_step_eq_pivot {n : Nat}
    (s : GJEState n) (i : Fin n) :
    (fullReduce s (i.val + 1)).matrix i i =
      tailPivotMatrix (fullReduce s i.val) i i i := by
  have hi : i.val < n := i.isLt
  have hk : (⟨i.val, hi⟩ : Fin n) = i := Fin.ext rfl
  rw [show i.val + 1 = Nat.succ i.val by omega]
  simp only [fullReduce]
  rw [dite_eq_left hi, hk]
  simp [fullStep]

/-- The operational nonzero-pivot success condition implies every final
    diagonal entry is nonzero; no extra final-state premise is required. -/
theorem fullReduce_final_diag_ne_zero {n : Nat}
    (s : GJEState n)
    (hpiv : forall t : Nat, forall ht : t < n,
      tailPivotMatrix (fullReduce s t) ⟨t, ht⟩ ⟨t, ht⟩ ⟨t, ht⟩ ≠ 0)
    (i : Fin n) :
    (fullReduce s n).matrix i i ≠ 0 := by
  have hle : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  have hstable := fullReduce_processed_column_stable s (i.val + 1)
    (n - (i.val + 1)) i i (Nat.lt_succ_self i.val)
  have hsum : i.val + 1 + (n - (i.val + 1)) = n := Nat.add_sub_of_le hle
  rw [hsum, fullReduce_diag_after_step_eq_pivot s i] at hstable
  rw [hstable]
  have hp := hpiv i.val i.isLt
  simpa using hp

/-- The vector produced by the final source scaling satisfies the final
    diagonal system. -/
theorem fullSolution_satisfies_final {n : Nat}
    (s : GJEState n)
    (hpiv : forall t : Nat, forall ht : t < n,
      tailPivotMatrix (fullReduce s t) ⟨t, ht⟩ ⟨t, ht⟩ ⟨t, ht⟩ ≠ 0) :
    stateSatisfies (fullReduce s n) (matrixInverseFullSolution s) := by
  classical
  intro i
  unfold matMulVec
  rw [Finset.sum_eq_single i]
  · rw [mul_comm]
    exact fullSolution_diag_equation s i
      (fullReduce_final_diag_ne_zero s hpiv i)
  · intro j _ hji
    rw [fullReduce_diagonal s hpiv i j (Ne.symm hji), zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- end-to-end exact correctness.** If every selected
    pivot is nonzero, the literal pivot/swap/eliminate/scale program returns a
    solution of the original system represented by `s`. -/
theorem mixedInverseResidualCorrect {n : Nat}
    (s : GJEState n)
    (hpiv : forall t : Nat, forall ht : t < n,
      tailPivotMatrix (fullReduce s t) ⟨t, ht⟩ ⟨t, ht⟩ ⟨t, ht⟩ ≠ 0) :
    stateSatisfies s (matrixInverseFullSolution s) := by
  exact (fullReduce_sameSolutions s hpiv n (matrixInverseFullSolution s)).mpr
    (fullSolution_satisfies_final s hpiv)

/-- Matrix/RHS presentation of the end-to-end theorem. -/
theorem solves_original {n : Nat}
    (A : Fin n -> Fin n -> Real) (b : Fin n -> Real)
    (hpiv : forall t : Nat, forall ht : t < n,
      tailPivotMatrix
          (fullReduce ({ matrix := A, rhs := b } : GJEState n) t)
          ⟨t, ht⟩ ⟨t, ht⟩ ⟨t, ht⟩ ≠ 0) :
    forall i : Fin n,
      matMulVec n A (matrixInverseFullSolution ({ matrix := A, rhs := b } : GJEState n)) i =
        b i := by
  exact mixedInverseResidualCorrect ({ matrix := A, rhs := b } : GJEState n) hpiv

/-- The active matrix block in the source's second GJE stage: only rows above
    the current pivot and columns at or to its right are updated. -/
abbrev gjeSourceActive {n : Nat} (k i j : Fin n) : Prop :=
  i.val < k.val ∧ k.val ≤ j.val

/-- Source-faithful rounded matrix step. Entries outside the active upper-right
    block are retained, as encoded by the displayed block `Delta_k`. -/
noncomputable def gjeSourceStepMatrix (fp : FPModel) (n : Nat)
    (U : Fin n -> Fin n -> Real) (k : Fin n) : Fin n -> Fin n -> Real :=
  fun i j => if gjeSourceActive k i j
    then gjeStepMatrix fp n U k i j
    else U i j

/-- Source-faithful rounded RHS step: only rows above the current pivot are
    updated in the second stage. -/
noncomputable def gjeSourceStepVec (fp : FPModel) (n : Nat)
    (U : Fin n -> Fin n -> Real) (k : Fin n) (x : Fin n -> Real) : Fin n -> Real :=
  fun i => if i.val < k.val then gjeStepVec fp n U k x i else x i

/-- The concrete local matrix error in the relation. -/
noncomputable def gjeSourceDelta (fp : FPModel) (n : Nat)
    (U : Fin n -> Fin n -> Real) (k : Fin n) : Fin n -> Fin n -> Real :=
  fun i j => gjeSourceStepMatrix fp n U k i j -
    matMul n (gjeStageMatrix n U k) U i j

/-- The concrete local RHS error in the relation. -/
noncomputable def gjeSourceF (fp : FPModel) (n : Nat)
    (U : Fin n -> Fin n -> Real) (k : Fin n) (x : Fin n -> Real) : Fin n -> Real :=
  fun i => gjeSourceStepVec fp n U k x i -
    matMulVec n (gjeStageMatrix n U k) x i

/-- An elementary GJE stage acts as the identity on entry `(i,j)` whenever
    either row `i` is not above the pivot or column `j` is left of it. -/
theorem gjeStageMatrix_mul_eq_self_of_inactive {n : Nat}
    (U : Fin n -> Fin n -> Real) (k i j : Fin n)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hinactive : k.val ≤ i.val ∨ j.val < k.val) :
    matMul n (gjeStageMatrix n U k) U i j = U i j := by
  rw [show matMul n (gjeStageMatrix n U k) U i j =
      U i j - gjeMultVec n U k i * U k j by
    exact gjeStageMatrix_mulVec_row n U k i j]
  rcases hinactive with hki | hjk
  · rw [gjeMultVec_zero_of_upper n U k i hUpper hki, zero_mul, sub_zero]
  · rw [hUpper k j hjk, mul_zero, sub_zero]

/-- The concrete matrix error is identically zero outside the displayed
    upper-right error block. -/
theorem gjeSourceDelta_zero_of_inactive {n : Nat}
    (fp : FPModel) (U : Fin n -> Fin n -> Real) (k i j : Fin n)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hinactive : k.val ≤ i.val ∨ j.val < k.val) :
    gjeSourceDelta fp n U k i j = 0 := by
  have hnot : ¬ gjeSourceActive k i j := by
    intro h
    rcases h with ⟨hik, hkj⟩
    rcases hinactive with hki | hjk <;> omega
  unfold gjeSourceDelta gjeSourceStepMatrix
  rw [ite_eq_right hnot, gjeStageMatrix_mul_eq_self_of_inactive U k i j hUpper hinactive]
  ring

/-- One source-faithful rounded matrix step preserves upper triangularity. -/
theorem gjeSourceStepMatrix_upper {n : Nat}
    (fp : FPModel) (U : Fin n -> Fin n -> Real) (k : Fin n)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0) :
    forall i j : Fin n, j.val < i.val ->
      gjeSourceStepMatrix fp n U k i j = 0 := by
  intro i j hji
  have hnot : ¬ gjeSourceActive k i j := by
    intro h
    rcases h with ⟨hik, hkj⟩
    omega
  simp [gjeSourceStepMatrix, hnot, hUpper i j hji]

/-- (14.25a-b), literal local matrix equation and support.** -/
theorem gjeSource_local_matrix {n : Nat}
    (fp : FPModel) (U : Fin n -> Fin n -> Real) (k : Fin n)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hpiv : U k k ≠ 0) (h3 : gammaValid fp 3) :
    (forall i j : Fin n,
      gjeSourceStepMatrix fp n U k i j =
        matMul n (gjeStageMatrix n U k) U i j +
          gjeSourceDelta fp n U k i j) ∧
    (forall i j : Fin n,
      |gjeSourceDelta fp n U k i j| ≤
        gamma fp 3 * matMul n (absMatrix n (gjeStageMatrix n U k))
          (absMatrix n U) i j) ∧
    (forall i j : Fin n, k.val ≤ i.val ->
      gjeSourceDelta fp n U k i j = 0) ∧
    (forall i j : Fin n, j.val < k.val ->
      gjeSourceDelta fp n U k i j = 0) := by
  constructor
  · intro i j
    unfold gjeSourceDelta
    ring
  constructor
  · intro i j
    by_cases hactive : gjeSourceActive k i j
    · have h := gjeStepMatrix_hComp fp n U k hpiv h3 i j
      unfold gjeSourceDelta matMul absMatrix
      rw [gjeSourceStepMatrix, ite_eq_left hactive]
      exact h
    · have hinactive : k.val ≤ i.val ∨ j.val < k.val := by
        unfold gjeSourceActive at hactive
        omega
      rw [gjeSourceDelta_zero_of_inactive fp U k i j hUpper hinactive,
        abs_zero]
      exact mul_nonneg (gamma_nonneg fp h3)
        (Finset.sum_nonneg (fun l _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  constructor
  · intro i j hki
    exact gjeSourceDelta_zero_of_inactive fp U k i j hUpper (Or.inl hki)
  · intro i j hjk
    exact gjeSourceDelta_zero_of_inactive fp U k i j hUpper (Or.inr hjk)

/-- An elementary stage acts as the identity on vector row `i` at or below
    the current pivot. -/
theorem gjeStageMatrix_vec_eq_self_of_inactive {n : Nat}
    (U : Fin n -> Fin n -> Real) (k i : Fin n) (x : Fin n -> Real)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hki : k.val ≤ i.val) :
    matMulVec n (gjeStageMatrix n U k) x i = x i := by
  unfold matMulVec
  rw [gjeStageMatrix_apply,
    gjeMultVec_zero_of_upper n U k i hUpper hki, zero_mul, sub_zero]

/-- The concrete RHS error has exactly the row support. -/
theorem gjeSourceF_zero_of_inactive {n : Nat}
    (fp : FPModel) (U : Fin n -> Fin n -> Real) (k i : Fin n) (x : Fin n -> Real)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hki : k.val ≤ i.val) :
    gjeSourceF fp n U k x i = 0 := by
  have hnot : ¬ i.val < k.val := by omega
  unfold gjeSourceF gjeSourceStepVec
  rw [ite_eq_right hnot, gjeStageMatrix_vec_eq_self_of_inactive U k i x hUpper hki]
  ring

/-- literal local RHS equation and support.** -/
theorem gjeSource_local_rhs {n : Nat}
    (fp : FPModel) (U : Fin n -> Fin n -> Real) (k : Fin n) (x : Fin n -> Real)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hpiv : U k k ≠ 0) (h3 : gammaValid fp 3) :
    (forall i : Fin n,
      gjeSourceStepVec fp n U k x i =
        matMulVec n (gjeStageMatrix n U k) x i +
          gjeSourceF fp n U k x i) ∧
    (forall i : Fin n,
      |gjeSourceF fp n U k x i| ≤
        gamma fp 3 * matMulVec n (absMatrix n (gjeStageMatrix n U k))
          (absVec n x) i) ∧
    (forall i : Fin n, k.val ≤ i.val ->
      gjeSourceF fp n U k x i = 0) := by
  constructor
  · intro i
    unfold gjeSourceF
    ring
  constructor
  · intro i
    by_cases hactive : i.val < k.val
    · have h := gjeStepVec_hComp fp n U k x hpiv h3 i
      unfold gjeSourceF matMulVec absMatrix absVec
      rw [gjeSourceStepVec, ite_eq_left hactive]
      exact h
    · have hki : k.val ≤ i.val := by omega
      rw [gjeSourceF_zero_of_inactive fp U k i x hUpper hki, abs_zero]
      exact mul_nonneg (gamma_nonneg fp h3)
        (Finset.sum_nonneg (fun l _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  · intro i hki
    exact gjeSourceF_zero_of_inactive fp U k i x hUpper hki

/-- A later GJE stage leaves an earlier supported local matrix error unchanged,
    which is the structural identity used between the relation. -/
theorem gjeStageMatrix_mul_sourceDelta_of_ge {n : Nat}
    (fp : FPModel) (Ufuture U : Fin n -> Fin n -> Real)
    (kfuture k : Fin n)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hkk : k.val ≤ kfuture.val) :
    matMul n (gjeStageMatrix n Ufuture kfuture)
        (gjeSourceDelta fp n U k) =
      gjeSourceDelta fp n U k := by
  funext i j
  change (∑ l : Fin n,
    gjeStageMatrix n Ufuture kfuture i l *
      gjeSourceDelta fp n U k l j) = _
  rw [gjeStageMatrix_apply]
  rw [gjeSourceDelta_zero_of_inactive fp U k kfuture j hUpper (Or.inl hkk)]
  ring

/-- A later GJE stage likewise leaves an earlier supported RHS error unchanged. -/
theorem gjeStageMatrix_mul_sourceF_of_ge {n : Nat}
    (fp : FPModel) (Ufuture U : Fin n -> Fin n -> Real)
    (kfuture k : Fin n) (x : Fin n -> Real)
    (hUpper : forall a b : Fin n, b.val < a.val -> U a b = 0)
    (hkk : k.val ≤ kfuture.val) :
    matMulVec n (gjeStageMatrix n Ufuture kfuture)
        (gjeSourceF fp n U k x) =
      gjeSourceF fp n U k x := by
  funext i
  unfold matMulVec
  rw [gjeStageMatrix_apply]
  rw [gjeSourceF_zero_of_inactive fp U k kfuture x hUpper hkk]
  ring

/-- Pointwise sum of the first `steps` local matrix errors. -/
noncomputable def matrixErrorSum {n : Nat}
    (E : Nat -> Fin n -> Fin n -> Real) (steps : Nat) : Fin n -> Fin n -> Real :=
  fun i j => ∑ t ∈ Finset.range steps, E t i j

/-- Pointwise sum of the first `steps` local RHS errors. -/
noncomputable def vecErrorSum {n : Nat}
    (f : Nat -> Fin n -> Real) (steps : Nat) : Fin n -> Real :=
  fun i => ∑ t ∈ Finset.range steps, f t i

@[simp] theorem matrixErrorSum_zero {n : Nat}
    (E : Nat -> Fin n -> Fin n -> Real) :
    matrixErrorSum E 0 = fun _ _ => 0 := by
  funext i j
  simp [matrixErrorSum]

theorem matrixErrorSum_succ {n : Nat}
    (E : Nat -> Fin n -> Fin n -> Real) (steps : Nat) :
    matrixErrorSum E (steps + 1) =
      fun i j => matrixErrorSum E steps i j + E steps i j := by
  funext i j
  simp [matrixErrorSum, Finset.sum_range_succ]

@[simp] theorem vecErrorSum_zero {n : Nat}
    (f : Nat -> Fin n -> Real) :
    vecErrorSum f 0 = fun _ => 0 := by
  funext i
  simp [vecErrorSum]

theorem vecErrorSum_succ {n : Nat}
    (f : Nat -> Fin n -> Real) (steps : Nat) :
    vecErrorSum f (steps + 1) =
      fun i => vecErrorSum f steps i + f steps i := by
  funext i
  simp [vecErrorSum, Finset.sum_range_succ]

/-- If a stage fixes every earlier local matrix error, it fixes their sum. -/
theorem matMul_matrixErrorSum_of_fixed {n : Nat}
    (A : Fin n -> Fin n -> Real) (E : Nat -> Fin n -> Fin n -> Real) :
    forall steps : Nat,
      (forall t : Nat, t < steps -> matMul n A (E t) = E t) ->
      matMul n A (matrixErrorSum E steps) =
        matrixErrorSum E steps := by
  intro steps
  induction steps with
  | zero =>
      intro _
      ext i j
      simp [matrixErrorSum, matMul]
  | succ steps ih =>
      intro hfix
      have hprev : forall t : Nat, t < steps -> matMul n A (E t) = E t :=
        fun t ht => hfix t (Nat.lt_trans ht (Nat.lt_succ_self steps))
      rw [show steps + 1 = Nat.succ steps by omega,
        matrixErrorSum_succ, matMul_add_right, ih hprev,
        hfix steps (Nat.lt_succ_self steps)]

/-- If a stage fixes every earlier local RHS error, it fixes their sum. -/
theorem matMulVec_vecErrorSum_of_fixed {n : Nat}
    (A : Fin n -> Fin n -> Real) (f : Nat -> Fin n -> Real) :
    forall steps : Nat,
      (forall t : Nat, t < steps -> matMulVec n A (f t) = f t) ->
      matMulVec n A (vecErrorSum f steps) =
        vecErrorSum f steps := by
  intro steps
  induction steps with
  | zero =>
      intro _
      ext i
      simp [vecErrorSum, matMulVec]
  | succ steps ih =>
      intro hfix
      have hprev : forall t : Nat, t < steps -> matMulVec n A (f t) = f t :=
        fun t ht => hfix t (Nat.lt_trans ht (Nat.lt_succ_self steps))
      rw [show steps + 1 = Nat.succ steps by omega,
        vecErrorSum_succ, matMulVec_add_right, ih hprev,
        hfix steps (Nat.lt_succ_self steps)]

/-- Exact telescoping with unpropagated matrix errors. The absence of stage
    products in front of the error sum is a conclusion of `hfuture`. -/
theorem gje_unpropagated_matrix_recurrence {n : Nat}
    (Nhat : Fin n -> Fin n -> Fin n -> Real)
    (V E : Nat -> Fin n -> Fin n -> Real) (start steps : Nat)
    (hidx : forall t : Nat, t < steps -> start + t < n)
    (hrec : forall t : Nat, (ht : t < steps) ->
      V (start + (t + 1)) =
        fun i j => matMul n (Nhat ⟨start + t, hidx t ht⟩) (V (start + t)) i j +
          E t i j)
    (hfuture : forall r q : Nat, r < q -> (hq : q < steps) ->
      matMul n (Nhat ⟨start + q, hidx q hq⟩) (E r) = E r) :
    V (start + steps) =
      fun i j =>
        matMul n (gje_cumulative_product n Nhat start (start + steps)) (V start) i j +
          matrixErrorSum E steps i j := by
  induction steps with
  | zero =>
      rw [Nat.add_zero,
        gje_cumulative_product_base n Nhat (le_refl start), matMul_id_left]
      funext i j
      simp [matrixErrorSum]
  | succ steps ih =>
      have hlt : steps < steps + 1 := Nat.lt_succ_self steps
      have htop : start + steps < n := hidx steps hlt
      have hidxPrev : forall t : Nat, t < steps -> start + t < n :=
        fun t ht => hidx t (Nat.lt_trans ht hlt)
      have hrecPrev : forall t : Nat, (ht : t < steps) ->
          V (start + (t + 1)) =
            fun i j => matMul n (Nhat ⟨start + t, hidxPrev t ht⟩) (V (start + t)) i j +
              E t i j := by
        intro t ht
        simpa using hrec t (Nat.lt_trans ht hlt)
      have hfuturePrev : forall r q : Nat, r < q -> (hq : q < steps) ->
          matMul n (Nhat ⟨start + q, hidxPrev q hq⟩) (E r) = E r := by
        intro r q hrq hq
        simpa using hfuture r q hrq (Nat.lt_trans hq hlt)
      have ih' := ih hidxPrev hrecPrev hfuturePrev
      let k : Fin n := ⟨start + steps, htop⟩
      let P := gje_cumulative_product n Nhat start (start + steps)
      have hstepIndex : start + (steps + 1) - 1 = start + steps := by omega
      have hprod : gje_cumulative_product n Nhat start (start + (steps + 1)) =
          matMul n (Nhat k) P := by
        have hstart : start < start + (steps + 1) := by omega
        have hfin : start + (steps + 1) - 1 < n := by
          rw [hstepIndex]
          exact htop
        rw [gje_cumulative_product_step n Nhat hstart hfin]
        simp [hstepIndex, k, P]
      have hfix : matMul n (Nhat k) (matrixErrorSum E steps) =
          matrixErrorSum E steps := by
        apply matMul_matrixErrorSum_of_fixed (A := Nhat k) (E := E) steps
        intro r hr
        simpa [k] using hfuture r steps hr hlt
      have hlast := hrec steps hlt
      have hlast' : V (start + (steps + 1)) =
          fun i j => matMul n (Nhat k) (V (start + steps)) i j + E steps i j := by
        simpa [k] using hlast
      rw [hlast', ih']
      rw [show matMul n (Nhat k)
          (fun a b => matMul n P (V start) a b +
            matrixErrorSum E steps a b) =
          (fun i j => matMul n (Nhat k) (matMul n P (V start)) i j +
            matMul n (Nhat k) (matrixErrorSum E steps) i j) by
        exact matMul_add_right n (Nhat k) (matMul n P (V start))
          (matrixErrorSum E steps)]
      rw [hfix, hprod, matMul_assoc, matrixErrorSum_succ]
      funext i j
      ring

/-- Vector counterpart of the support-driven unpropagated recurrence. -/
theorem gje_unpropagated_rhs_recurrence {n : Nat}
    (Nhat : Fin n -> Fin n -> Fin n -> Real)
    (xseq f : Nat -> Fin n -> Real) (start steps : Nat)
    (hidx : forall t : Nat, t < steps -> start + t < n)
    (hrec : forall t : Nat, (ht : t < steps) ->
      xseq (start + (t + 1)) =
        fun i => matMulVec n (Nhat ⟨start + t, hidx t ht⟩) (xseq (start + t)) i +
          f t i)
    (hfuture : forall r q : Nat, r < q -> (hq : q < steps) ->
      matMulVec n (Nhat ⟨start + q, hidx q hq⟩) (f r) = f r) :
    xseq (start + steps) =
      fun i =>
        matMulVec n (gje_cumulative_product n Nhat start (start + steps)) (xseq start) i +
          vecErrorSum f steps i := by
  induction steps with
  | zero =>
      rw [Nat.add_zero,
        gje_cumulative_product_base n Nhat (le_refl start), matMulVec_id]
      funext i
      simp [vecErrorSum]
  | succ steps ih =>
      have hlt : steps < steps + 1 := Nat.lt_succ_self steps
      have htop : start + steps < n := hidx steps hlt
      have hidxPrev : forall t : Nat, t < steps -> start + t < n :=
        fun t ht => hidx t (Nat.lt_trans ht hlt)
      have hrecPrev : forall t : Nat, (ht : t < steps) ->
          xseq (start + (t + 1)) =
            fun i => matMulVec n (Nhat ⟨start + t, hidxPrev t ht⟩)
              (xseq (start + t)) i + f t i := by
        intro t ht
        simpa using hrec t (Nat.lt_trans ht hlt)
      have hfuturePrev : forall r q : Nat, r < q -> (hq : q < steps) ->
          matMulVec n (Nhat ⟨start + q, hidxPrev q hq⟩) (f r) = f r := by
        intro r q hrq hq
        simpa using hfuture r q hrq (Nat.lt_trans hq hlt)
      have ih' := ih hidxPrev hrecPrev hfuturePrev
      let k : Fin n := ⟨start + steps, htop⟩
      let P := gje_cumulative_product n Nhat start (start + steps)
      have hstepIndex : start + (steps + 1) - 1 = start + steps := by omega
      have hprod : gje_cumulative_product n Nhat start (start + (steps + 1)) =
          matMul n (Nhat k) P := by
        have hstart : start < start + (steps + 1) := by omega
        have hfin : start + (steps + 1) - 1 < n := by
          rw [hstepIndex]
          exact htop
        rw [gje_cumulative_product_step n Nhat hstart hfin]
        simp [hstepIndex, k, P]
      have hfix : matMulVec n (Nhat k) (vecErrorSum f steps) =
          vecErrorSum f steps := by
        apply matMulVec_vecErrorSum_of_fixed (A := Nhat k) (f := f) steps
        intro r hr
        simpa [k] using hfuture r steps hr hlt
      have hlast := hrec steps hlt
      have hlast' : xseq (start + (steps + 1)) =
          fun i => matMulVec n (Nhat k) (xseq (start + steps)) i + f steps i := by
        simpa [k] using hlast
      rw [hlast', ih']
      rw [show matMulVec n (Nhat k)
          (fun a => matMulVec n P (xseq start) a + vecErrorSum f steps a) =
          (fun i => matMulVec n (Nhat k) (matMulVec n P (xseq start)) i +
            matMulVec n (Nhat k) (vecErrorSum f steps) i) by
        exact matMulVec_add_right n (Nhat k) (matMulVec n P (xseq start))
          (vecErrorSum f steps)]
      rw [hfix, hprod, vecErrorSum_succ]
      funext i
      rw [matMulVec_matMul]
      ring

/-- Guarded sequence of the concrete local matrix errors. In the source range
    the guard is discharged by the stage-index hypothesis. -/
noncomputable def gjeSourceDeltaSeq (fp : FPModel) (n : Nat)
    (V : Nat -> Fin n -> Fin n -> Real) (start : Nat) :
    Nat -> Fin n -> Fin n -> Real :=
  fun t => if h : start + t < n then
    gjeSourceDelta fp n (V (start + t)) ⟨start + t, h⟩
  else fun _ _ => 0

/-- Guarded sequence of the concrete local RHS errors. -/
noncomputable def gjeSourceFSeq (fp : FPModel) (n : Nat)
    (V : Nat -> Fin n -> Fin n -> Real) (xseq : Nat -> Fin n -> Real)
    (start : Nat) : Nat -> Fin n -> Real :=
  fun t => if h : start + t < n then
    gjeSourceF fp n (V (start + t)) ⟨start + t, h⟩ (xseq (start + t))
  else fun _ => 0

theorem gjeSourceDeltaSeq_of_lt (fp : FPModel) (n : Nat)
    (V : Nat -> Fin n -> Fin n -> Real) (start t : Nat) (ht : start + t < n) :
    gjeSourceDeltaSeq fp n V start t =
      gjeSourceDelta fp n (V (start + t)) ⟨start + t, ht⟩ := by
  unfold gjeSourceDeltaSeq
  rw [dite_eq_left ht]

theorem gjeSourceFSeq_of_lt (fp : FPModel) (n : Nat)
    (V : Nat -> Fin n -> Fin n -> Real) (xseq : Nat -> Fin n -> Real)
    (start t : Nat) (ht : start + t < n) :
    gjeSourceFSeq fp n V xseq start t =
      gjeSourceF fp n (V (start + t)) ⟨start + t, ht⟩ (xseq (start + t)) := by
  unfold gjeSourceFSeq
  rw [dite_eq_left ht]

/-- All iterates of the source-faithful second stage remain upper triangular. -/
theorem gjeSourceSeq_upper {n : Nat} (fp : FPModel)
    (V : Nat -> Fin n -> Fin n -> Real) (start steps : Nat)
    (hidx : forall t : Nat, t < steps -> start + t < n)
    (hV0 : forall i j : Fin n, j.val < i.val -> V start i j = 0)
    (hVrec : forall t : Nat, (ht : t < steps) ->
      V (start + (t + 1)) =
        gjeSourceStepMatrix fp n (V (start + t)) ⟨start + t, hidx t ht⟩) :
    forall t : Nat, t ≤ steps ->
      forall i j : Fin n, j.val < i.val -> V (start + t) i j = 0 := by
  intro t
  induction t with
  | zero =>
      intro _ i j hji
      simpa using hV0 i j hji
  | succ t ih =>
      intro ht i j hji
      have htstep : t < steps := by omega
      rw [hVrec t htstep]
      exact gjeSourceStepMatrix_upper fp (V (start + t))
        ⟨start + t, hidx t htstep⟩ (ih (by omega)) i j hji

/-- concrete source loop before setting the final diagonal
    to the identity.** The plain sum of local errors is derived from their
    proved support; no unpropagated-sum premise is accepted. -/
theorem gjeSource_matrix_unpropagated {n : Nat}
    (fp : FPModel) (V : Nat -> Fin n -> Fin n -> Real) (start steps : Nat)
    (hidx : forall t : Nat, t < steps -> start + t < n)
    (hV0 : forall i j : Fin n, j.val < i.val -> V start i j = 0)
    (hVrec : forall t : Nat, (ht : t < steps) ->
      V (start + (t + 1)) =
        gjeSourceStepMatrix fp n (V (start + t)) ⟨start + t, hidx t ht⟩) :
    V (start + steps) =
      fun i j =>
        matMul n (gje_cumulative_product n (gjeSeqStages n V)
          start (start + steps)) (V start) i j +
        matrixErrorSum (gjeSourceDeltaSeq fp n V start) steps i j := by
  have hUpper := gjeSourceSeq_upper fp V start steps hidx hV0 hVrec
  have hrec : forall t : Nat, (ht : t < steps) ->
      V (start + (t + 1)) =
        fun i j => matMul n
            (gjeSeqStages n V ⟨start + t, hidx t ht⟩)
            (V (start + t)) i j +
          gjeSourceDeltaSeq fp n V start t i j := by
    intro t ht
    rw [hVrec t ht]
    funext i j
    rw [gjeSourceDeltaSeq_of_lt fp n V start t (hidx t ht)]
    unfold gjeSourceDelta
    simp [gjeSeqStages]
  have hfuture : forall r q : Nat, r < q -> (hq : q < steps) ->
      matMul n
          (gjeSeqStages n V ⟨start + q, hidx q hq⟩)
          (gjeSourceDeltaSeq fp n V start r) =
        gjeSourceDeltaSeq fp n V start r := by
    intro r q hrq hq
    have hr : r < steps := Nat.lt_trans hrq hq
    rw [gjeSourceDeltaSeq_of_lt fp n V start r (hidx r hr)]
    simpa [gjeSeqStages] using
      gjeStageMatrix_mul_sourceDelta_of_ge fp (V (start + q))
        (V (start + r)) ⟨start + q, hidx q hq⟩ ⟨start + r, hidx r hr⟩
        (hUpper r (Nat.le_of_lt hr)) (by
          change start + r ≤ start + q
          exact Nat.add_le_add_left (Nat.le_of_lt hrq) start)
  exact gje_unpropagated_matrix_recurrence
    (gjeSeqStages n V) V (gjeSourceDeltaSeq fp n V start)
    start steps hidx hrec hfuture

/-- concrete source RHS loop.** As, every
    future-stage action on an earlier `f_k` is discharged from proved support. -/
theorem gjeSource_rhs_unpropagated {n : Nat}
    (fp : FPModel) (V : Nat -> Fin n -> Fin n -> Real)
    (xseq : Nat -> Fin n -> Real) (start steps : Nat)
    (hidx : forall t : Nat, t < steps -> start + t < n)
    (hV0 : forall i j : Fin n, j.val < i.val -> V start i j = 0)
    (hVrec : forall t : Nat, (ht : t < steps) ->
      V (start + (t + 1)) =
        gjeSourceStepMatrix fp n (V (start + t)) ⟨start + t, hidx t ht⟩)
    (hxrec : forall t : Nat, (ht : t < steps) ->
      xseq (start + (t + 1)) =
        gjeSourceStepVec fp n (V (start + t)) ⟨start + t, hidx t ht⟩
          (xseq (start + t))) :
    xseq (start + steps) =
      fun i => matMulVec n
          (gje_cumulative_product n (gjeSeqStages n V) start (start + steps))
          (xseq start) i +
        vecErrorSum (gjeSourceFSeq fp n V xseq start) steps i := by
  have hUpper := gjeSourceSeq_upper fp V start steps hidx hV0 hVrec
  have hrec : forall t : Nat, (ht : t < steps) ->
      xseq (start + (t + 1)) =
        fun i => matMulVec n
            (gjeSeqStages n V ⟨start + t, hidx t ht⟩)
            (xseq (start + t)) i +
          gjeSourceFSeq fp n V xseq start t i := by
    intro t ht
    rw [hxrec t ht]
    funext i
    rw [gjeSourceFSeq_of_lt fp n V xseq start t (hidx t ht)]
    unfold gjeSourceF
    simp [gjeSeqStages]
  have hfuture : forall r q : Nat, r < q -> (hq : q < steps) ->
      matMulVec n
          (gjeSeqStages n V ⟨start + q, hidx q hq⟩)
          (gjeSourceFSeq fp n V xseq start r) =
        gjeSourceFSeq fp n V xseq start r := by
    intro r q hrq hq
    have hr : r < steps := Nat.lt_trans hrq hq
    rw [gjeSourceFSeq_of_lt fp n V xseq start r (hidx r hr)]
    simpa [gjeSeqStages] using
      gjeStageMatrix_mul_sourceF_of_ge fp (V (start + q))
        (V (start + r)) ⟨start + q, hidx q hq⟩ ⟨start + r, hidx r hr⟩
        (xseq (start + r)) (hUpper r (Nat.le_of_lt hr)) (by
          change start + r ≤ start + q
          exact Nat.add_le_add_left (Nat.le_of_lt hrq) start)
  exact gje_unpropagated_rhs_recurrence
    (gjeSeqStages n V) xseq (gjeSourceFSeq fp n V xseq start)
    start steps hidx hrec hfuture

/-- The sequence-level forms of (14.25a-b) and the relation. Every equation,
    bound, and support clause is obtained from the concrete rounded source
    step; none appears among the hypotheses. -/
theorem gjeSource_sequence_local_errorb {n : Nat}
    (fp : FPModel) (V : Nat -> Fin n -> Fin n -> Real)
    (xseq : Nat -> Fin n -> Real) (start steps : Nat)
    (hidx : forall t : Nat, t < steps -> start + t < n)
    (hV0 : forall i j : Fin n, j.val < i.val -> V start i j = 0)
    (hVrec : forall t : Nat, (ht : t < steps) ->
      V (start + (t + 1)) =
        gjeSourceStepMatrix fp n (V (start + t)) ⟨start + t, hidx t ht⟩)
    (hxrec : forall t : Nat, (ht : t < steps) ->
      xseq (start + (t + 1)) =
        gjeSourceStepVec fp n (V (start + t)) ⟨start + t, hidx t ht⟩
          (xseq (start + t)))
    (hpiv : forall t : Nat, (ht : t < steps) ->
      V (start + t) ⟨start + t, hidx t ht⟩ ⟨start + t, hidx t ht⟩ ≠ 0)
    (h3 : gammaValid fp 3) :
    forall t : Nat, (ht : t < steps) ->
      (forall i j : Fin n,
        V (start + (t + 1)) i j =
          matMul n (gjeSeqStages n V ⟨start + t, hidx t ht⟩)
            (V (start + t)) i j +
          gjeSourceDeltaSeq fp n V start t i j) ∧
      (forall i j : Fin n,
        |gjeSourceDeltaSeq fp n V start t i j| ≤
          gamma fp 3 * matMul n
            (absMatrix n (gjeSeqStages n V ⟨start + t, hidx t ht⟩))
            (absMatrix n (V (start + t))) i j) ∧
      (forall i j : Fin n, start + t ≤ i.val ->
        gjeSourceDeltaSeq fp n V start t i j = 0) ∧
      (forall i j : Fin n, j.val < start + t ->
        gjeSourceDeltaSeq fp n V start t i j = 0) ∧
      (forall i : Fin n,
        xseq (start + (t + 1)) i =
          matMulVec n (gjeSeqStages n V ⟨start + t, hidx t ht⟩)
            (xseq (start + t)) i +
          gjeSourceFSeq fp n V xseq start t i) ∧
      (forall i : Fin n,
        |gjeSourceFSeq fp n V xseq start t i| ≤
          gamma fp 3 * matMulVec n
            (absMatrix n (gjeSeqStages n V ⟨start + t, hidx t ht⟩))
            (absVec n (xseq (start + t))) i) ∧
      (forall i : Fin n, start + t ≤ i.val ->
        gjeSourceFSeq fp n V xseq start t i = 0) := by
  have hUpper := gjeSourceSeq_upper fp V start steps hidx hV0 hVrec
  intro t ht
  have hU := hUpper t (Nat.le_of_lt ht)
  have hM := gjeSource_local_matrix fp (V (start + t))
    ⟨start + t, hidx t ht⟩ hU (hpiv t ht) h3
  have hF := gjeSource_local_rhs fp (V (start + t))
    ⟨start + t, hidx t ht⟩ (xseq (start + t)) hU (hpiv t ht) h3
  have hDelta := gjeSourceDeltaSeq_of_lt fp n V start t (hidx t ht)
  have hLocalF := gjeSourceFSeq_of_lt fp n V xseq start t (hidx t ht)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hVrec t ht, hDelta]
    simpa [gjeSeqStages] using hM.1 i j
  · intro i j
    rw [hDelta]
    simpa [gjeSeqStages] using hM.2.1 i j
  · intro i j hki
    rw [hDelta]
    exact hM.2.2.1 i j hki
  · intro i j hjk
    rw [hDelta]
    exact hM.2.2.2 i j hjk
  · intro i
    rw [hxrec t ht, hLocalF]
    simpa [gjeSeqStages] using hF.1 i
  · intro i
    rw [hLocalF]
    simpa [gjeSeqStages] using hF.2.1 i
  · intro i hki
    rw [hLocalF]
    exact hF.2.2 i hki

/-- literal source indices `k = 2,...,n`.**

    With `V 1 = U_2 = U`, `V n = I`, and zero-based `Fin` index `1+t`
    representing the stage `k = 2+t`, the two displayed equations have
    the exact unpropagated sums printed. -/
theorem gjeSource_unpropagated_errors {n : Nat}
    (fp : FPModel) (V : Nat -> Fin n -> Fin n -> Real)
    (xseq : Nat -> Fin n -> Real) (hnpos : 1 ≤ n)
    (hV0 : forall i j : Fin n, j.val < i.val -> V 1 i j = 0)
    (hVrec : forall t : Nat, (ht : t < n - 1) ->
      V (1 + (t + 1)) =
        gjeSourceStepMatrix fp n (V (1 + t))
          ⟨1 + t, by omega⟩)
    (hxrec : forall t : Nat, (ht : t < n - 1) ->
      xseq (1 + (t + 1)) =
        gjeSourceStepVec fp n (V (1 + t))
          ⟨1 + t, by omega⟩ (xseq (1 + t)))
    (hVfinal : V n = idMatrix n) :
    idMatrix n =
        (fun i j =>
          matMul n (gje_cumulative_product n (gjeSeqStages n V) 1 n)
            (V 1) i j +
          matrixErrorSum (gjeSourceDeltaSeq fp n V 1) (n - 1) i j) ∧
      xseq n =
        (fun i =>
          matMulVec n (gje_cumulative_product n (gjeSeqStages n V) 1 n)
            (xseq 1) i +
          vecErrorSum (gjeSourceFSeq fp n V xseq 1) (n - 1) i) := by
  have hidx : forall t : Nat, t < n - 1 -> 1 + t < n := by omega
  have hVrec' : forall t : Nat, (ht : t < n - 1) ->
      V (1 + (t + 1)) =
        gjeSourceStepMatrix fp n (V (1 + t)) ⟨1 + t, hidx t ht⟩ := by
    intro t ht
    simpa using hVrec t ht
  have hxrec' : forall t : Nat, (ht : t < n - 1) ->
      xseq (1 + (t + 1)) =
        gjeSourceStepVec fp n (V (1 + t)) ⟨1 + t, hidx t ht⟩
          (xseq (1 + t)) := by
    intro t ht
    simpa using hxrec t ht
  have hM := gjeSource_matrix_unpropagated fp V 1 (n - 1)
    hidx hV0 hVrec'
  have hX := gjeSource_rhs_unpropagated fp V xseq 1 (n - 1)
    hidx hV0 hVrec' hxrec'
  have hsum : 1 + (n - 1) = n := by omega
  constructor
  · rw [hsum, hVfinal] at hM
    simpa [hsum] using hM
  · rw [hsum] at hX
    simpa [hsum] using hX

/-- One coupled matrix/RHS step of the source-faithful second stage. -/
noncomputable def gjeSourceStepState {n : Nat} (fp : FPModel)
    (s : GJEState n) (k : Fin n) : GJEState n where
  matrix := gjeSourceStepMatrix fp n s.matrix k
  rhs := gjeSourceStepVec fp n s.matrix k s.rhs

/-- The actual recursively executed second-stage trace. The natural argument
    is the number of completed stages; `start+t` is the matrix stage index. -/
noncomputable def gjeSourceTrace {n : Nat} (fp : FPModel) (start : Nat)
    (s : GJEState n) : Nat -> GJEState n
  | 0 => s
  | t + 1 => if h : start + t < n then
      gjeSourceStepState fp (gjeSourceTrace fp start s t)
        ⟨start + t, h⟩
    else gjeSourceTrace fp start s t

/-- Absolute-indexed matrix view of the recursively executed trace. -/
noncomputable def gjeSourceTraceMatrix {n : Nat} (fp : FPModel)
    (start : Nat) (s : GJEState n) (q : Nat) : Fin n -> Fin n -> Real :=
  (gjeSourceTrace fp start s (q - start)).matrix

/-- Absolute-indexed RHS view of the recursively executed trace. -/
noncomputable def gjeSourceTraceRhs {n : Nat} (fp : FPModel)
    (start : Nat) (s : GJEState n) (q : Nat) : Fin n -> Real :=
  (gjeSourceTrace fp start s (q - start)).rhs

theorem gjeSourceTraceMatrix_rec {n : Nat} (fp : FPModel)
    (start : Nat) (s : GJEState n) (t : Nat) (ht : start + t < n) :
    gjeSourceTraceMatrix fp start s (start + (t + 1)) =
      gjeSourceStepMatrix fp n
        (gjeSourceTraceMatrix fp start s (start + t)) ⟨start + t, ht⟩ := by
  simp [gjeSourceTraceMatrix, gjeSourceTrace,
    gjeSourceStepState, ht]

theorem gjeSourceTraceRhs_rec {n : Nat} (fp : FPModel)
    (start : Nat) (s : GJEState n) (t : Nat) (ht : start + t < n) :
    gjeSourceTraceRhs fp start s (start + (t + 1)) =
      gjeSourceStepVec fp n
        (gjeSourceTraceMatrix fp start s (start + t)) ⟨start + t, ht⟩
        (gjeSourceTraceRhs fp start s (start + t)) := by
  simp [gjeSourceTraceRhs, gjeSourceTraceMatrix,
    gjeSourceTrace, gjeSourceStepState, ht]

/-- Fully executed form of the relation. Unlike the sequence adapter above,
    this theorem has no matrix or RHS recurrence hypothesis: both traces are
    projections of `gjeSourceTrace`, and their recurrences are reduced
    by definition before applying the support-driven sum theorem. -/
theorem gjeSourceTrace_unpropagated_errors {n : Nat}
    (fp : FPModel) (s : GJEState n) (hnpos : 1 ≤ n)
    (hUpper : forall i j : Fin n, j.val < i.val -> s.matrix i j = 0)
    (hfinal : (gjeSourceTrace fp 1 s (n - 1)).matrix = idMatrix n) :
    let V := gjeSourceTraceMatrix fp 1 s
    let xseq := gjeSourceTraceRhs fp 1 s
    idMatrix n =
        (fun i j =>
          matMul n (gje_cumulative_product n (gjeSeqStages n V) 1 n)
            (V 1) i j +
          matrixErrorSum (gjeSourceDeltaSeq fp n V 1) (n - 1) i j) ∧
      xseq n =
        (fun i =>
          matMulVec n (gje_cumulative_product n (gjeSeqStages n V) 1 n)
            (xseq 1) i +
          vecErrorSum (gjeSourceFSeq fp n V xseq 1) (n - 1) i) := by
  let V := gjeSourceTraceMatrix fp 1 s
  let xseq := gjeSourceTraceRhs fp 1 s
  have hidx : forall t : Nat, t < n - 1 -> 1 + t < n := by omega
  have hV0 : forall i j : Fin n, j.val < i.val -> V 1 i j = 0 := by
    intro i j hji
    simpa [V, gjeSourceTraceMatrix] using! hUpper i j hji
  have hVrec : forall t : Nat, (ht : t < n - 1) ->
      V (1 + (t + 1)) =
        gjeSourceStepMatrix fp n (V (1 + t)) ⟨1 + t, hidx t ht⟩ := by
    intro t ht
    exact gjeSourceTraceMatrix_rec fp 1 s t (hidx t ht)
  have hxrec : forall t : Nat, (ht : t < n - 1) ->
      xseq (1 + (t + 1)) =
        gjeSourceStepVec fp n (V (1 + t)) ⟨1 + t, hidx t ht⟩
          (xseq (1 + t)) := by
    intro t ht
    exact gjeSourceTraceRhs_rec fp 1 s t (hidx t ht)
  have hVfinal : V n = idMatrix n := by
    have hsum : n - 1 = n - 1 := rfl
    simpa [V, gjeSourceTraceMatrix, hsum] using hfinal
  exact gjeSource_unpropagated_errors fp V xseq hnpos hV0 hVrec hxrec hVfinal

end MatrixInverseAnalysis
end NumStability
