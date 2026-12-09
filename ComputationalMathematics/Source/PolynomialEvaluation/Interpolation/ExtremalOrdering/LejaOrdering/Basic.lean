import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Analysis.FloatingPointArithmetic.IeeeSpecialValueOperations.Results
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.PolynomialEvaluation.Interpolation.LejaOrdering.Basic

/-!
# LejaOrdering Basic

Canonical destination for material split out of
`NumStability.Algorithms.Ch5LejaProducer` by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

/-- The score maximized at one Leja selection step.  At the first step it is
`|x|`; subsequently it is the product of distances from the already selected
prefix. -/
noncomputable def LejaListScore (chosen : List ℝ) (x : ℝ) : ℝ :=
  match chosen with
  | [] => |x|
  | _ => (chosen.map fun y => |x - y|).prod

/-- List-native certificate for an actual greedy Leja trace.  Unlike
`IsLejaGreedyTrace`, this predicate records the remaining candidates at every
stage, which lets the producer prove that each selected head is a maximizer. -/
def LejaListTrace : List ℝ → List ℝ → Prop
  | _, [] => True
  | chosen, x :: remaining =>
      (∀ y ∈ x :: remaining,
        LejaListScore chosen y ≤ LejaListScore chosen x) ∧
      LejaListTrace (chosen ++ [x]) remaining

/-- The finite-list argmax used by the producer. -/
noncomputable def LejaListArgmax
    (chosen remaining : List ℝ) (hne : remaining ≠ []) : ℝ :=
  (remaining.argmax (LejaListScore chosen)).get (by
    rw [Option.isSome_iff_ne_none]
    intro hnone
    exact hne (List.argmax_eq_none.mp hnone))

theorem LejaListArgmax_mem_argmax
    (chosen remaining : List ℝ) (hne : remaining ≠ []) :
    LejaListArgmax chosen remaining hne ∈
      remaining.argmax (LejaListScore chosen) := by
  unfold LejaListArgmax
  exact Option.get_mem _

theorem LejaListArgmax_mem
    (chosen remaining : List ℝ) (hne : remaining ≠ []) :
    LejaListArgmax chosen remaining hne ∈ remaining :=
  List.argmax_mem (LejaListArgmax_mem_argmax chosen remaining hne)

theorem LejaListArgmax_is_max
    (chosen remaining : List ℝ) (hne : remaining ≠ [])
    {y : ℝ} (hy : y ∈ remaining) :
    LejaListScore chosen y ≤
      LejaListScore chosen (LejaListArgmax chosen remaining hne) :=
  List.le_of_mem_argmax hy
    (LejaListArgmax_mem_argmax chosen remaining hne)

/-- Repeatedly move a finite-list argmax to the front and erase that occurrence
from the remaining list.  The prefix parameter is the already selected part;
the recursion is finite because each step erases one member. -/
noncomputable def LejaGreedyAux
    (chosen remaining : List ℝ) : List ℝ :=
  if hne : remaining = [] then []
  else
    let x := LejaListArgmax chosen remaining hne
    x :: LejaGreedyAux (chosen ++ [x]) (remaining.erase x)
termination_by remaining.length
decreasing_by
  have hx := LejaListArgmax_mem chosen remaining hne
  have hlen := List.length_erase_add_one hx
  omega

/-- The producer only reorders its remaining list; it neither drops nor
duplicates an input occurrence. -/
theorem LejaGreedyAux_perm
    (chosen remaining : List ℝ) :
    (LejaGreedyAux chosen remaining).Perm remaining := by
  rw [LejaGreedyAux]
  split_ifs with hne
  · subst remaining
    simp
  · let x := LejaListArgmax chosen remaining hne
    have hx : x ∈ remaining :=
      LejaListArgmax_mem chosen remaining hne
    have ih := LejaGreedyAux_perm
      (chosen ++ [x]) (remaining.erase x)
    exact (List.Perm.cons x ih).trans (List.perm_cons_erase hx).symm
termination_by remaining.length
decreasing_by
  have hx := LejaListArgmax_mem chosen remaining hne
  have hlen := List.length_erase_add_one hx
  omega

/-- Every head emitted by the producer is a genuine argmax over the candidates
remaining at that stage. -/
theorem LejaGreedyAux_isTrace
    (chosen remaining : List ℝ) :
    LejaListTrace chosen (LejaGreedyAux chosen remaining) := by
  rw [LejaGreedyAux]
  split_ifs with hne
  · simp [LejaListTrace]
  · let x := LejaListArgmax chosen remaining hne
    have hx : x ∈ remaining :=
      LejaListArgmax_mem chosen remaining hne
    have hperm := LejaGreedyAux_perm
      (chosen ++ [x]) (remaining.erase x)
    have ih := LejaGreedyAux_isTrace
      (chosen ++ [x]) (remaining.erase x)
    constructor
    · intro y hy
      apply LejaListArgmax_is_max chosen remaining hne
      have hy' : y ∈ x :: LejaGreedyAux
          (chosen ++ [x]) (remaining.erase x) := hy
      obtain rfl | hyTail := List.mem_cons.mp hy'
      · exact hx
      · exact List.mem_of_mem_erase ((hperm.mem_iff).mp hyTail)
    · exact ih
termination_by remaining.length
decreasing_by
  have hx := LejaListArgmax_mem chosen remaining hne
  have hlen := List.length_erase_add_one hx
  omega

/-- The produced Leja reordering of a finite input list. -/
noncomputable def LejaGreedyList (input : List ℝ) : List ℝ :=
  LejaGreedyAux [] input

theorem LejaGreedyList_perm (input : List ℝ) :
    (LejaGreedyList input).Perm input :=
  LejaGreedyAux_perm [] input

theorem LejaGreedyList_isTrace (input : List ℝ) :
    LejaListTrace [] (LejaGreedyList input) :=
  LejaGreedyAux_isTrace [] input

/-- Dropping `j` selected values from a list trace leaves the corresponding
trace with those values appended to the already selected list. -/
theorem LejaListTrace.drop
    {chosen output : List ℝ} (htrace : LejaListTrace chosen output)
    (j : ℕ) :
    LejaListTrace (chosen ++ output.take j) (output.drop j) := by
  induction j generalizing chosen output with
  | zero => simpa using htrace
  | succ j ih =>
      cases output with
      | nil => simp [LejaListTrace]
      | cons x remaining =>
          have htail :
              LejaListTrace (chosen ++ [x]) remaining := htrace.2
          simpa [List.take, List.drop, List.append_assoc] using
            (ih htail)

/-- The natural-indexed node sequence associated with a finite output list.
Indices outside the list are sent to zero; source-facing uses stay inside the
proved finite range. -/
def LejaNodesOfList (output : List ℝ) : ℕ → ℝ :=
  fun i => output.getD i 0

/-- The prefix product is exactly the product of distances from the
finite list prefix. -/
theorem LejaPrefixProduct_nodesOfList
    (output : List ℝ) (j i : ℕ) (hj : j ≤ output.length) :
    lejaPrefixProduct (LejaNodesOfList output) j i =
      ((output.take j).map
        fun y => |LejaNodesOfList output i - y|).prod := by
  induction j with
  | zero => simp [lejaPrefixProduct, LejaNodesOfList]
  | succ j ih =>
      have hjlt : j < output.length := by omega
      rw [lejaPrefixProduct_succ, ih (by omega)]
      simp only [List.map_take]
      rw [List.prod_take_succ _ j (by simpa using hjlt)]
      simp only [List.getElem_map]
      simp only [LejaNodesOfList,
        List.getD_eq_getElem output 0 hjlt]

/-- A list trace supplies the exact greedy maximum inequality at any selected
stage `j` and any later candidate position `i`. -/
theorem LejaListTrace.score_getD_le
    {output : List ℝ} (htrace : LejaListTrace [] output)
    {j i : ℕ} (hj : j < output.length) (hji : j ≤ i)
    (hi : i < output.length) :
    LejaListScore (output.take j) (output.getD i 0) ≤
      LejaListScore (output.take j) (output.getD j 0) := by
  have hdrop := htrace.drop j
  rw [List.drop_eq_getElem_cons hj] at hdrop
  have hiDrop : i - j < (output.drop j).length := by
    simp
    omega
  have hcandidate : output[i] ∈ output.drop j := by
    have hget : (output.drop j)[i - j] = output[i] := by
      simp only [List.getElem_drop]
      congr 1
      omega
    rw [← hget]
    exact List.getElem_mem _
  rw [List.drop_eq_getElem_cons hj] at hcandidate
  rw [List.getD_eq_getElem output 0 hi,
    List.getD_eq_getElem output 0 hj]
  exact hdrop.1 output[i] hcandidate

/-- For a nonempty selected prefix, the list-native score is the
prefix product. -/
theorem LejaListScore_take_eq_prefixProduct
    (output : List ℝ) (j i : ℕ) (hjpos : 1 ≤ j)
    (hj : j ≤ output.length) :
    LejaListScore (output.take j) (LejaNodesOfList output i) =
      lejaPrefixProduct (LejaNodesOfList output) j i := by
  have htake : output.take j ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp
    omega
  rw [LejaPrefixProduct_nodesOfList output j i hj]
  cases hprefix : output.take j with
  | nil => exact (htake hprefix).elim
  | cons x xs => simp [LejaListScore]

/-- Run the finite Leja producer on the `n + 1` entries of a source vector. -/
noncomputable def LejaGreedyVectorList {n : ℕ}
    (nodes : Fin (n + 1) → ℝ) : List ℝ :=
  LejaGreedyList (List.ofFn nodes)

/-- The natural-indexed sequence obtained from the produced finite list.
Only indices `0, ..., n` occur in the correctness contract. -/
noncomputable def LejaGreedyVectorNodes {n : ℕ}
    (nodes : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  LejaNodesOfList (LejaGreedyVectorList nodes)

/-- The producer is a reordering of all and only the supplied `n + 1`
entries, including multiplicities. -/
theorem LejaGreedyVectorList_perm {n : ℕ}
    (nodes : Fin (n + 1) → ℝ) :
    (LejaGreedyVectorList nodes).Perm (List.ofFn nodes) := by
  exact LejaGreedyList_perm (List.ofFn nodes)

theorem LejaGreedyVectorList_length {n : ℕ}
    (nodes : Fin (n + 1) → ℝ) :
    (LejaGreedyVectorList nodes).length = n + 1 := by
  simpa using (LejaGreedyVectorList_perm nodes).length_eq

/-- The actual finite producer satisfies the greedy trace contract used by
the API. Thus the previous certificate-only statement is now fed
by a construction from every finite input vector. -/
theorem LejaGreedyVectorNodes_isTrace {n : ℕ}
    (nodes : Fin (n + 1) → ℝ) :
    IsLejaGreedyTrace (LejaGreedyVectorNodes nodes) n := by
  let output := LejaGreedyVectorList nodes
  have hlen : output.length = n + 1 := by
    simpa [output] using LejaGreedyVectorList_length nodes
  have htrace : LejaListTrace [] output := by
    simpa [output, LejaGreedyVectorList] using
      LejaGreedyList_isTrace (List.ofFn nodes)
  constructor
  · intro i hi
    have hzero : 0 < output.length := by omega
    have hi' : i < output.length := by omega
    have hscore := htrace.score_getD_le
      (j := 0) (i := i) hzero (Nat.zero_le i) hi'
    simpa [LejaListScore, LejaGreedyVectorNodes, LejaNodesOfList, output] using hscore
  · intro j hjpos hjn i hji hi
    have hj' : j < output.length := by omega
    have hi' : i < output.length := by omega
    have hscore := htrace.score_getD_le
      (j := j) (i := i) hj' hji hi'
    change LejaListScore (output.take j)
        (LejaNodesOfList output i) ≤
      LejaListScore (output.take j)
        (LejaNodesOfList output j) at hscore
    rw [LejaListScore_take_eq_prefixProduct output j i hjpos (by omega),
      LejaListScore_take_eq_prefixProduct output j j hjpos (by omega)]
      at hscore
    simpa [LejaGreedyVectorNodes, output] using hscore

/-- Hence every output of the finite producer is a Leja ordering in the exact
sense of the,b). -/
theorem LejaGreedyVectorNodes_isLejaOrdering {n : ℕ}
    (nodes : Fin (n + 1) → ℝ) :
    IsLejaOrdering (LejaGreedyVectorNodes nodes) n :=
  (LejaGreedyVectorNodes_isTrace nodes).isLejaOrdering

/-- Source-facing producer theorem: every finite vector has an explicit
greedy Leja reordering, and that output preserves the input multiset. -/
theorem leja_greedy_producer_correct {n : ℕ}
    (nodes : Fin (n + 1) → ℝ) :
    (LejaGreedyVectorList nodes).Perm (List.ofFn nodes) ∧
      IsLejaGreedyTrace (LejaGreedyVectorNodes nodes) n ∧
      IsLejaOrdering (LejaGreedyVectorNodes nodes) n := by
  exact ⟨LejaGreedyVectorList_perm nodes,
    LejaGreedyVectorNodes_isTrace nodes,
    LejaGreedyVectorNodes_isLejaOrdering nodes⟩

/-- The abstract arithmetic budget attached to the standard incremental Leja
selection scheme is exactly `n²`.  This theorem deliberately remains separate
from the functional list producer: it does not pretend that Lean's opaque
`List.argmax` implementation or evaluation strategy is a machine-cost model. -/
theorem leja_abstract_selection_budget_eq_square (n : ℕ) :
    lejaGreedyFlopCount n = n * n :=
  lejaGreedyFlopCount_eq_square n

end NumStability
