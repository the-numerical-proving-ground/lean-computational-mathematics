/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Matrix.PermanentMultiplicity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Permanents of repeated triangular coordinates

Repeating labels in an upper-triangular matrix leaves only permutation terms that preserve every label. Their number is the product of the fiber-cardinality factorials, so the permanent is that multiplicity factor times the product of the selected diagonal entries. No distinctness or positivity of the entries is needed.
-/

set_option autoImplicit false
open scoped BigOperators
namespace Matrix

/-- A permutation that changes a finite label tuple raises at least one label. -/
theorem exists_lt_label_perm_of_ne {ι : Type*} [Fintype ι] {n : ℕ}
    (f : ι → Fin n) (σ : Equiv.Perm ι) (h : ¬ ∀ i, f (σ i) = f i) :
    ∃ i, f i < f (σ i) := by
  classical
  by_contra! hle
  have heq := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) =>
    (show (f (σ i)).val ≤ (f i).val from hle i))).mp
    (Equiv.sum_comp σ (fun i => (f i).val))
  apply h
  intro i
  exact Fin.ext (heq i (Finset.mem_univ i))

/-- Repeated coordinates of an upper-triangular matrix have only label-preserving terms. -/
theorem permanent_submatrix_eq_multiplicity_mul_diag
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hM : M.BlockTriangular id) (f : ι → Fin n) :
    permanent (fun i j => M (f i) (f j)) =
      (((∏ a : Fin n, Nat.factorial (Fintype.card {i // f i = a})) : ℕ) : R) *
        ∏ i, M (f i) (f i) := by
  classical
  calc
    _ = permanent (fun i j => if f i = f j then (1 : R) else 0) *
        ∏ i, M (f i) (f i) := by
      simp only [permanent, Finset.sum_mul, Fintype.prod_boole]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : ∀ i, f (σ i) = f i
      · rw [ite_eq_left h,one_mul]
        exact Finset.prod_congr rfl (fun i _ => by rw [h i])
      · rw [ite_eq_right h,zero_mul]
        obtain ⟨i,hi⟩ := exists_lt_label_perm_of_ne f σ h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hM hi)
    _ = _ := by rw [permanent_ite_eq_prod_factorial_card_fiber]

end Matrix
