import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Genuine finite-coordinate replacement chains

An explicit coordinate-prefix replacement connects any two
finite tuples. It stays in the literal coordinate box, changes one coordinate
at each step, and telescoping plus the pinned finite Cauchy--Schwarz inequality
control scalar oscillation by the sum of actual one-coordinate oscillations.
There is no norm instance, derivative, probability or Poincare premise here.
The empty tuple is included. Product Fubini and interval FTC are later steps.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace NumStability.Analysis.Calculus.FiniteCoordinateReplacement

/-- Replace exactly the first k coordinates by their values in y. -/
def coordinateMix {n : ℕ} {α : Type*} (x y : Fin n → α) (k : ℕ) : Fin n → α :=
  fun i => if i.val < k then y i else x i

/-- Before the first replacement, the tuple is literally x. -/
theorem coordinateMix_zero {n : ℕ} {α : Type*} (x y : Fin n → α) :
    coordinateMix x y 0 = x := by
  funext i
  simp only [coordinateMix, Nat.not_lt_zero, ite_false]

/-- After all n replacements, the tuple is literally y, also when n is zero. -/
theorem coordinateMix_all {n : ℕ} {α : Type*} (x y : Fin n → α) :
    coordinateMix x y n = y := by
  funext i
  exact ite_eq_left i.isLt

/-- Each genuine finite replacement is the actual single-coordinate update. -/
theorem coordinateMix_succ {n : ℕ} {α : Type*} (x y : Fin n → α) (i : Fin n) :
    coordinateMix x y (i.val + 1) = Function.update (coordinateMix x y i.val) i (y i) := by
  classical
  funext j
  by_cases hji : j = i
  · subst j
    simp only [coordinateMix, Nat.lt_succ_self, ite_true, Function.update_self]
  · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [coordinateMix, Function.update_of_ne hji, hlt]

/-- The replacement chain stays in the actual box whenever its two endpoints
belong to that box. No convexity or callback for intermediate points is assumed. -/
theorem coordinateMix_mem_pi {n : ℕ} {α : Type*} (S : Fin n → Set α)
    {x y : Fin n → α} (hx : ∀ i, x i ∈ S i) (hy : ∀ i, y i ∈ S i) (k : ℕ) :
    ∀ i, coordinateMix x y k i ∈ S i := by
  intro i
  unfold coordinateMix
  split_ifs
  · exact hy i
  · exact hx i

/-- Actual telescoping and finite Cauchy--Schwarz give the coordinate-chain
square bound. The n=0 case proves itself from equality of the empty tuples. -/
theorem sub_sq_le_coordinate_replacement_sum {n : ℕ} {α : Type*}
    (f : (Fin n → α) → ℝ) (x y : Fin n → α) :
    (f y - f x) ^ 2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n,
      (f (coordinateMix x y (k + 1)) - f (coordinateMix x y k)) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
    (f := fun k => f (coordinateMix x y (k + 1)) - f (coordinateMix x y k))
  rw [Finset.sum_range_sub (fun k => f (coordinateMix x y k)) n] at h
  simpa only [coordinateMix_all, coordinateMix_zero, Finset.card_range] using h

end NumStability.Analysis.Calculus.FiniteCoordinateReplacement
