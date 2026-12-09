--

import Mathlib.Data.List.Permutation
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace NumStability

/-!
# Ordered Partial Sums

The problem asks for all recursive-summation outputs for
`{1, 2, 3, 4, M, -M}` when `M` is so large that adding the total small sum to
`M` is absorbed (`fl(10 + M) = M`).

The finite model below records the source-shaped consequences used by the
the result: small integer additions are exact, any accumulated small sum up to
`10` is lost when a large term is added, small terms added while a large term
is outstanding are lost, and `M` cancels exactly with `-M`.  The exhaustive
theorem then enumerates all six-term recursive orders.
-/

/-- The six formal inputs of. -/
inductive OrderedSummationTerm where
  | one
  | two
  | three
  | four
  | posM
  | negM
  deriving DecidableEq, Repr

namespace OrderedSummationTerm

/-- Real interpretation of a formal term. -/
def realValue (M : ℝ) : OrderedSummationTerm → ℝ
  | one => 1
  | two => 2
  | three => 3
  | four => 4
  | posM => M
  | negM => -M

/-- The small nonnegative contribution carried by a formal term. -/
def smallValue : OrderedSummationTerm → ℕ
  | one => 1
  | two => 2
  | three => 3
  | four => 4
  | posM => 0
  | negM => 0

end OrderedSummationTerm

/-- Symbolic recursive-summation accumulator for the absorbing-large-`M`
regime in. -/
inductive OrderedSummationAccumulator where
  | small (s : ℕ)
  | posLarge
  | negLarge
  deriving DecidableEq, Repr

open OrderedSummationTerm OrderedSummationAccumulator

/-- One rounded recursive-summation step in the absorbing-large-`M` regime. -/
def orderedSummationStep : OrderedSummationAccumulator → OrderedSummationTerm → OrderedSummationAccumulator
  | small s, one => small (s + 1)
  | small s, two => small (s + 2)
  | small s, three => small (s + 3)
  | small s, four => small (s + 4)
  | small _s, posM => posLarge
  | small _s, negM => negLarge
  | posLarge, negM => small 0
  | negLarge, posM => small 0
  | posLarge, _ => posLarge
  | negLarge, _ => negLarge

/-- Numeric output represented by the symbolic accumulator.

For complete permutations the final state is small; the large
fallback branches make the function total on arbitrary lists. -/
def orderedSummationAccumulatorOutput : OrderedSummationAccumulator → ℕ
  | small s => s
  | posLarge => 0
  | negLarge => 0

/-- A single symbolic step cannot increase the visible small output by more
than the small contribution of the consumed term. -/
theorem orderedSummationAccumulatorOutput_step_le
    (acc : OrderedSummationAccumulator) (x : OrderedSummationTerm) :
    orderedSummationAccumulatorOutput (orderedSummationStep acc x) ≤
      orderedSummationAccumulatorOutput acc + OrderedSummationTerm.smallValue x := by
  cases acc <;> cases x <;>
    simp [orderedSummationStep, orderedSummationAccumulatorOutput,
      OrderedSummationTerm.smallValue]

/-- The source multiset `{1,2,3,4,M,-M}` as a concrete list. -/
def orderedSummationSource : List OrderedSummationTerm :=
  [one, two, three, four, posM, negM]

/-- Symbolic recursive evaluation of a order. -/
def orderedSummationEval (xs : List OrderedSummationTerm) : OrderedSummationAccumulator :=
  xs.foldl orderedSummationStep (small 0)

/-- Numeric output of a symbolic recursive order. -/
def orderedSummationOutput (xs : List OrderedSummationTerm) : ℕ :=
  orderedSummationAccumulatorOutput (orderedSummationEval xs)

/-- For any continuation, the symbolic output is bounded by the current visible
small accumulator plus the total small value still present in the list. -/
theorem orderedSummationFold_output_le
    (acc : OrderedSummationAccumulator) :
    ∀ xs : List OrderedSummationTerm,
      orderedSummationAccumulatorOutput (xs.foldl orderedSummationStep acc) ≤
        orderedSummationAccumulatorOutput acc +
          (xs.map OrderedSummationTerm.smallValue).sum
  | [] => by
      simp
  | x :: xs => by
      have hrec := orderedSummationFold_output_le (orderedSummationStep acc x) xs
      have hstep := orderedSummationAccumulatorOutput_step_le acc x
      calc
        orderedSummationAccumulatorOutput ((x :: xs).foldl orderedSummationStep acc)
            = orderedSummationAccumulatorOutput (xs.foldl orderedSummationStep
                (orderedSummationStep acc x)) := rfl
        _ ≤ orderedSummationAccumulatorOutput (orderedSummationStep acc x) +
              (xs.map OrderedSummationTerm.smallValue).sum := hrec
        _ ≤ (orderedSummationAccumulatorOutput acc + OrderedSummationTerm.smallValue x) +
              (xs.map OrderedSummationTerm.smallValue).sum := by
            exact Nat.add_le_add_right hstep _
        _ = orderedSummationAccumulatorOutput acc +
              ((x :: xs).map OrderedSummationTerm.smallValue).sum := by
            simp
            omega

/-- The output of any symbolic order is bounded by the total small
value in that order. -/
theorem orderedSummationOutput_le_smallValue_sum (xs : List OrderedSummationTerm) :
    orderedSummationOutput xs ≤ (xs.map OrderedSummationTerm.smallValue).sum := by
  simpa [orderedSummationOutput, orderedSummationEval, orderedSummationAccumulatorOutput] using
    orderedSummationFold_output_le (small 0) xs

/-- List sum is invariant under permutation for natural-number lists. -/
theorem orderedSummation_nat_list_sum_eq_of_perm {xs ys : List ℕ}
    (hperm : xs.Perm ys) : xs.sum = ys.sum := by
  induction hperm with
  | nil => simp
  | cons x hperm ih => simp [ih]
  | swap x y zs =>
      simp [List.sum_cons]
      omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The exact real sum of the six source terms is `10`. -/
theorem orderedSummationSource_exact_sum (M : ℝ) :
    (orderedSummationSource.map (OrderedSummationTerm.realValue M)).sum = 10 := by
  simp [orderedSummationSource, OrderedSummationTerm.realValue]
  norm_num

/-- The small contributions in the source list sum to `10`. -/
theorem orderedSummationSource_smallValue_sum :
    (orderedSummationSource.map OrderedSummationTerm.smallValue).sum = 10 := by
  simp [orderedSummationSource, OrderedSummationTerm.smallValue]

/-- All outputs obtained by recursively summing all permutations of the six
 terms in the absorbing-large-`M` model. -/
def orderedSummationPossibleOutputs : Finset ℕ :=
  (orderedSummationSource.permutations.map orderedSummationOutput).toFinset

/-- Every recursive order of the six terms produces a value in `0, ..., 10`. -/
theorem orderedSummationOutput_mem_Icc_of_perm (xs : List OrderedSummationTerm)
    (hxs : xs.Perm orderedSummationSource) :
    orderedSummationOutput xs ∈ Finset.Icc 0 10 := by
  have hsmallPerm :
      (xs.map OrderedSummationTerm.smallValue).Perm
        (orderedSummationSource.map OrderedSummationTerm.smallValue) :=
    hxs.map OrderedSummationTerm.smallValue
  have hsmallSum :
      (xs.map OrderedSummationTerm.smallValue).sum = 10 := by
    rw [orderedSummation_nat_list_sum_eq_of_perm hsmallPerm,
      orderedSummationSource_smallValue_sum]
  have hout := orderedSummationOutput_le_smallValue_sum xs
  rw [Finset.mem_Icc]
  constructor
  · exact Nat.zero_le _
  · omega

/-- A concrete order attaining each requested output in `0, ..., 10`.

Terms before the adjacent `M, -M` pair are lost; terms after that cancellation
are summed exactly. -/
def orderedSummationWitnessOrder : ℕ → List OrderedSummationTerm
  | 0 => [one, two, three, four, posM, negM]
  | 1 => [two, three, four, posM, negM, one]
  | 2 => [one, three, four, posM, negM, two]
  | 3 => [one, two, four, posM, negM, three]
  | 4 => [one, two, three, posM, negM, four]
  | 5 => [two, three, posM, negM, one, four]
  | 6 => [one, three, posM, negM, two, four]
  | 7 => [one, two, posM, negM, three, four]
  | 8 => [two, posM, negM, one, three, four]
  | 9 => [one, posM, negM, two, three, four]
  | 10 => [posM, negM, one, two, three, four]
  | _ => orderedSummationSource

/-- Each concrete witness order is a permutation of the source six terms. -/
theorem orderedSummationWitnessOrder_perm (k : ℕ)
    (hk : k ∈ Finset.Icc 0 10) :
    (orderedSummationWitnessOrder k).Perm orderedSummationSource := by
  rw [Finset.mem_Icc] at hk
  have hcases :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
        k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- The concrete witness order for `k` evaluates to `k`. -/
theorem orderedSummationWitnessOrder_output (k : ℕ)
    (hk : k ∈ Finset.Icc 0 10) :
    orderedSummationOutput (orderedSummationWitnessOrder k) = k := by
  rw [Finset.mem_Icc] at hk
  have hcases :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
        k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    rfl

/-- Every value in `0, ..., 10` is attained by some recursive order of the
six terms. -/
theorem orderedSummationEvery_Icc_output_attained (k : ℕ)
    (hk : k ∈ Finset.Icc 0 10) :
    ∃ xs : List OrderedSummationTerm,
      xs.Perm orderedSummationSource ∧ orderedSummationOutput xs = k := by
  exact ⟨orderedSummationWitnessOrder k, orderedSummationWitnessOrder_perm k hk,
    orderedSummationWitnessOrder_output k hk⟩

/-- Exhaustive answer to: the possible outputs are precisely
`0, 1, ..., 10`. -/
theorem orderedSummationPossibleOutputs_eq_Icc :
    orderedSummationPossibleOutputs = Finset.Icc 0 10 := by
  ext k
  constructor
  · intro hk
    rcases (by
        simpa [orderedSummationPossibleOutputs] using hk :
          ∃ xs : List OrderedSummationTerm,
            xs ∈ orderedSummationSource.permutations ∧ orderedSummationOutput xs = k) with
      ⟨xs, hmem, hout⟩
    have hperm : xs.Perm orderedSummationSource :=
      List.mem_permutations.mp hmem
    rw [← hout]
    exact orderedSummationOutput_mem_Icc_of_perm xs hperm
  · intro hk
    rcases orderedSummationEvery_Icc_output_attained k hk with
      ⟨xs, hperm, hout⟩
    have hmem : xs ∈ orderedSummationSource.permutations :=
      List.mem_permutations.mpr hperm
    have hmemList : orderedSummationOutput xs ∈
        orderedSummationSource.permutations.map orderedSummationOutput :=
      List.mem_map.mpr ⟨xs, hmem, rfl⟩
    have hposs : orderedSummationOutput xs ∈ orderedSummationPossibleOutputs := by
      simpa [orderedSummationPossibleOutputs] using hmemList
    simpa [hout] using hposs

/-- Bidirectional packaged form of the exhaustive answer. -/
theorem orderedSummation_outputs_exactly_Icc :
    (∀ xs : List OrderedSummationTerm,
        xs.Perm orderedSummationSource → orderedSummationOutput xs ∈ Finset.Icc 0 10) ∧
      (∀ k : ℕ,
        k ∈ Finset.Icc 0 10 →
          ∃ xs : List OrderedSummationTerm,
            xs.Perm orderedSummationSource ∧ orderedSummationOutput xs = k) := by
  exact ⟨orderedSummationOutput_mem_Icc_of_perm, orderedSummationEvery_Icc_output_attained⟩

end NumStability
