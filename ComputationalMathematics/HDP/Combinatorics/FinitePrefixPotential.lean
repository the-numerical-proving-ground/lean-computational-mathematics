import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Natural-valued potentials of finite order prefixes

For a finite downward-closed prefix `P` of a linear order, every point removed
from `P` precedes every point added by a replacement set `S`. If `P` and `S`
have the same cardinality, replacing `S` by `P` strictly decreases the sum of
any strictly increasing natural-valued potential unless the sets agree.

The ambient linear order need not be finite. Empty prefixes and the unchanged
set are included in the weak inequality. These lemmas provide a finite
termination potential; they make no assertion about neighborhood sizes,
isoperimetry, or a source-specific compression algorithm.

## Main results

* `difference_points_lt`: comparison of points in the two set differences.
* `sum_strict_of_prefix_ne`: strict decrease for a changed equal-sized set.
* `sum_le_of_prefix`: the weak inequality including equality and empty sets.
-/

noncomputable section
open scoped BigOperators
namespace NumStability.Combinatorics.FinitePrefixPotential

/-- Every removed prefix point precedes every replacement point. -/
theorem difference_points_lt {α : Type*} [LinearOrder α]
    (P S : Finset α)
    (hP : ∀ x ∈ P, ∀ y, y < x → y ∈ P)
    {x y : α} (hx : x ∈ P \ S) (hy : y ∈ S \ P) : x < y := by
  classical
  by_contra hnot
  rcases lt_or_eq_of_le (le_of_not_gt hnot) with hyx | hyx
  · exact (Finset.mem_sdiff.mp hy).2 (hP x (Finset.mem_sdiff.mp hx).1 y hyx)
  · subst y
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1

/-- Replacing a finite order prefix by a different set of the same size
strictly increases every strictly increasing natural potential sum. -/
theorem sum_strict_of_prefix_ne {α : Type*} [LinearOrder α]
    (P S : Finset α) (w : α → ℕ) (hw : StrictMono w)
    (hP : ∀ x ∈ P, ∀ y, y < x → y ∈ P)
    (hcard : P.card = S.card) (hne : P ≠ S) :
    (∑ x ∈ P, w x) < ∑ x ∈ S, w x := by
  classical
  let D := P \ S
  let E := S \ P
  have hD : D.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    have hsub : P ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.symm.le)
  have hDE : D.card = E.card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
  let a := D.max' hD
  have ha : a ∈ D := Finset.max'_mem D hD
  have hsmall (x : α) (hx : x ∈ D) : w x ≤ w a :=
    hw.monotone (Finset.le_max' D x hx)
  have hlarge (y : α) (hy : y ∈ E) : w a + 1 ≤ w y :=
    Nat.succ_le_of_lt (hw (difference_points_lt P S hP ha hy))
  have hsumD : (∑ x ∈ D, w x) ≤ D.card * w a := by
    calc
      _ ≤ ∑ _x ∈ D, w a := Finset.sum_le_sum (fun x hx => hsmall x hx)
      _ = _ := by simp
  have hsumE : E.card * (w a + 1) ≤ ∑ y ∈ E, w y := by
    calc
      _ = ∑ _y ∈ E, (w a + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun y hy => hlarge y hy)
  have hpos : 0 < D.card := Finset.card_pos.mpr hD
  rw [← hDE] at hsumE
  simp only [Nat.mul_add, Nat.mul_one] at hsumE
  have hdiff : (∑ x ∈ D, w x) < ∑ y ∈ E, w y := by omega
  have hsplitP := Finset.sum_inter_add_sum_sdiff P S w
  have hsplitS := Finset.sum_inter_add_sum_sdiff S P w
  rw [Finset.inter_comm S P] at hsplitS
  dsimp only [D, E] at hdiff
  omega

/-- The weak inequality also retains the unchanged-prefix case. -/
theorem sum_le_of_prefix {α : Type*} [LinearOrder α]
    (P S : Finset α) (w : α → ℕ) (hw : StrictMono w)
    (hP : ∀ x ∈ P, ∀ y, y < x → y ∈ P)
    (hcard : P.card = S.card) :
    (∑ x ∈ P, w x) ≤ ∑ x ∈ S, w x := by
  by_cases h : P = S
  · subst S
    exact le_rfl
  · exact (sum_strict_of_prefix_ne P S w hw hP hcard h).le

end NumStability.Combinatorics.FinitePrefixPotential
end
