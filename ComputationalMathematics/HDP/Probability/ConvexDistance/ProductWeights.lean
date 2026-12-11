import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite product weights

Real weights, finite event masses and splitting a weighted product by one coordinate.
-/

noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Probability.ConvexDistance.ProductWeights
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The total weight `∑ x ∈ A, w x` of the finite set `A`. -/
def mass (w : α → ℝ) (A : Finset α) : ℝ := ∑ x ∈ A, w x

omit [Fintype α] [DecidableEq α] in
theorem mass_nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (A : Finset α) :
    0 ≤ mass w A := Finset.sum_nonneg fun x _ => hw x

omit [Fintype α] [DecidableEq α] in
theorem mass_mono {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    {A B : Finset α} (h : A ⊆ B) : mass w A ≤ mass w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

omit [DecidableEq α] in
theorem mass_le_one {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (A : Finset α) : mass w A ≤ 1 := by
  calc
    mass w A ≤ mass w Finset.univ := mass_mono hw (Finset.subset_univ A)
    _ = 1 := hs

omit [Fintype α] [DecidableEq α] in
theorem nonempty_of_mass_pos {w : α → ℝ} {A : Finset α}
    (h : 0 < mass w A) : A.Nonempty := by
  by_contra hn
  have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  simp [mass, he] at h

/-- The section `{b | (a, b) ∈ A}` of `A` at `a`. -/
def fiber (a : α) (A : Finset (α × β)) : Finset β :=
  Finset.univ.filter fun b => (a,b) ∈ A

omit [Fintype α] in
theorem fiber_subset_projection (a : α) (A : Finset (α × β)) :
    fiber a A ⊆ A.image Prod.snd := by
  intro b hb
  exact Finset.mem_image.mpr ⟨(a,b), (Finset.mem_filter.mp hb).2, rfl⟩

omit [Fintype α] in
theorem fiber_mass_le_projection {v : β → ℝ} (hv : ∀ b, 0 ≤ v b)
    (a : α) (A : Finset (α × β)) :
    mass v (fiber a A) ≤ mass v (A.image Prod.snd) :=
  mass_mono hv (fiber_subset_projection a A)

theorem mass_product_split (w : α → ℝ) (v : β → ℝ)
    (A : Finset (α × β)) :
    mass (fun z => w z.1 * v z.2) A = ∑ a, w a * mass v (fiber a A) := by
  classical
  calc
    mass (fun z => w z.1 * v z.2) A =
        ∑ z : α × β, if z ∈ A then w z.1 * v z.2 else 0 := by
      simp [mass]
    _ = ∑ a, w a * mass v (fiber a A) := by
      rw [Fintype.sum_prod_type]
      simp only [mass, fiber, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp

/-- The product weight `∏ i, w i (x i)` of the tuple `x`. -/
def productWeight {n : ℕ} (w : Fin n → α → ℝ) (x : Fin n → α) : ℝ :=
  ∏ i, w i (x i)

omit [Fintype α] [DecidableEq α] in
theorem productWeight_nonneg {n : ℕ} {w : Fin n → α → ℝ}
    (hw : ∀ i a, 0 ≤ w i a) (x : Fin n → α) : 0 ≤ productWeight w x :=
  Finset.prod_nonneg fun i _ => hw i (x i)

omit [DecidableEq α] in
theorem productWeight_sum {n : ℕ} (w : Fin n → α → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) : ∑ x, productWeight w x = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum]
  simp_rw [hw]
  simp

omit [Fintype α] [DecidableEq α] in
theorem productWeight_cons {n : ℕ} (w : Fin (n+1) → α → ℝ)
    (a : α) (x : Fin n → α) :
    productWeight w (Fin.cons a x) = w 0 a * productWeight (fun i => w i.succ) x := by
  simp [productWeight, Fin.prod_univ_succ]

end NumStability.HDP.Probability.ConvexDistance.ProductWeights
end
