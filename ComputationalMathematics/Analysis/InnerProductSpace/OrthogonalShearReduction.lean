/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TupleShears

/-!
# Finite shear reduction to an orthogonal tuple

Unnormalized Gram–Schmidt is realized by a finite list of actual side shears. At stage i, the earlier sides have their Gram–Schmidt values and the remaining sides still have their original values. The next shear subtracts precisely the earlier projections, including zero-vector projections through the ordinary zero-division convention. The resulting tuple is pairwise orthogonal, with zero entries allowed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

/-- The tuple after the first r Gram–Schmidt shears. -/
def orthogonalPrefix (x : Fin k → H) (r : ℕ) : Fin k → H :=
  fun j => if j.val < r then InnerProductSpace.gramSchmidt ℝ x j else x j

/-- Only earlier sides receive coefficients in the next genuine side shear. -/
def orthogonalShearCoefficients (x : Fin k → H) (i : Fin k) : Fin k → ℝ :=
  fun j => if j < i then
    -(inner ℝ (InnerProductSpace.gramSchmidt ℝ x j) (x i) /
      ‖InnerProductSpace.gramSchmidt ℝ x j‖^2) else 0

/-- One actual side shear advances the exact original-data Gram–Schmidt prefix. -/
theorem sideShear_orthogonalPrefix (x : Fin k → H) (i : Fin k) :
    sideShear (orthogonalPrefix x i.val) i (orthogonalShearCoefficients x i) =
      orthogonalPrefix x (i.val+1) := by
  classical
  have hs : (∑ j ∈ Finset.univ.erase i,
      orthogonalShearCoefficients x i j • orthogonalPrefix x i.val j) =
      -(∑ j ∈ Finset.Iio i,
        (inner ℝ (InnerProductSpace.gramSchmidt ℝ x j) (x i) /
          ‖InnerProductSpace.gramSchmidt ℝ x j‖^2) • InnerProductSpace.gramSchmidt ℝ x j) := by
    have hsub : Finset.Iio i ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hj).ne,Finset.mem_univ j⟩
    rw [←Finset.sum_subset hsub (fun j _ hj => by
      have hn : ¬ (j < i) := by simpa only [Finset.mem_Iio] using hj
      simp [orthogonalShearCoefficients,hn])]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j < i := Finset.mem_Iio.mp hj
    have hjv : j.val < i.val := hji
    simp [orthogonalShearCoefficients,hji,orthogonalPrefix,hjv,neg_smul]
  ext j
  by_cases hji : j = i
  · subst j
    rw [sideShear,Function.update_self,hs]
    simp only [orthogonalPrefix,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true]
    rw [←sub_eq_add_neg]
    exact sub_eq_iff_eq_add.mpr (InnerProductSpace.gramSchmidt_def'' ℝ x i)
  · rw [sideShear,Function.update_of_ne hji]
    have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp only [orthogonalPrefix]
    have he : (j.val < i.val) = (j.val < i.val+1) := propext (by omega)
    simp only [he]

/-- A finite list of genuine operations, all acting on the current tuple. -/
def orthogonalShearOps (x : Fin k → H) : (r : ℕ) → r ≤ k → List (Fin k × (Fin k → ℝ))
  | 0, _ => []
  | r+1, h => orthogonalShearOps x r (Nat.le_of_succ_le h) ++
      [(⟨r,Nat.lt_of_succ_le h⟩,orthogonalShearCoefficients x ⟨r,Nat.lt_of_succ_le h⟩)]

/-- The operation list has the exact prefix tuple as its actual fold result. -/
theorem applyShears_orthogonalShearOps (x : Fin k → H) (r : ℕ) (h : r ≤ k) :
    applyShears (orthogonalShearOps x r h) x = orthogonalPrefix x r := by
  induction r with
  | zero =>
    change x = orthogonalPrefix x 0
    funext j
    simp only [orthogonalPrefix,Nat.not_lt_zero,ite_false]
  | succ r ih =>
    simp only [orthogonalShearOps,applyShears,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [←applyShears,ih]
    exact sideShear_orthogonalPrefix x ⟨r,Nat.lt_of_succ_le h⟩

/-- Every finite tuple reaches an actual pairwise orthogonal tuple by finitely many allowed shears. -/
theorem exists_applyShears_pairwise_orthogonal (x : Fin k → H) :
    ∃ ops : List (Fin k × (Fin k → ℝ)),
      Pairwise (fun i j => inner ℝ (applyShears ops x i) (applyShears ops x j) = 0) := by
  refine ⟨orthogonalShearOps x k le_rfl,?_⟩
  rw [applyShears_orthogonalShearOps]
  have he : orthogonalPrefix x k = InnerProductSpace.gramSchmidt ℝ x := by
    funext j
    exact ite_eq_left j.isLt
  rw [he]
  exact InnerProductSpace.gramSchmidt_pairwise_orthogonal ℝ x

end NumStability
