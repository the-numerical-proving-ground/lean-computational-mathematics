/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions

/-!
# Single-slot sums on finite tensor products

The additive tensor map inserts the same linear map into each slot and sums those actual tensor endomorphisms. Its action satisfies the full Leibniz formulas on normalized alternating and symmetric products, so it preserves both complete arbitrary-vector spans. Factor eigen-equations give the sum eigenvalue without a distinctness assumption.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
section Algebra
variable [AddCommGroup H] [Module ℂ H]

/-- The actual tensor endomorphism with one selected nonidentity factor. -/
def singleSlotMap (A : H →ₗ[ℂ] H) (j : ι) :
    PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H) :=
  map (fun i => if i = j then A else LinearMap.id)

/-- The sum of exactly one single-slot insertion per index, including the empty sum. -/
def additiveMap (A : H →ₗ[ℂ] H) :
    PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H) :=
  ∑ j : ι, singleSlotMap A j

omit [Fintype ι] in
/-- The selected factor acts on that slot of every actual elementary tensor. -/
@[simp] theorem singleSlotMap_tprod (A : H →ₗ[ℂ] H) (j : ι) (x : ι → H) :
    singleSlotMap A j (tprod ℂ x) = tprod ℂ (Function.update x j (A (x j))) := by
  rw [singleSlotMap,map_tprod]
  congr 1
  funext i
  by_cases hi : i = j <;> simp [hi]

/-- The full elementary action is the exact sum of the slot replacements. -/
theorem additiveMap_tprod (A : H →ₗ[ℂ] H) (x : ι → H) :
    additiveMap A (tprod ℂ x) = ∑ j : ι, tprod ℂ (Function.update x j (A (x j))) := by
  simp only [additiveMap,LinearMap.sum_apply,singleSlotMap_tprod]

/-- Every pure factor eigenpair gives its additive tensor eigen-equation, with no nonvanishing premise. -/
theorem additiveMap_tprod_eigen_equation (A : H →ₗ[ℂ] H) (α : ι → ℂ) (x : ι → H)
    (hA : ∀ i, A (x i) = α i • x i) :
    additiveMap A (tprod ℂ x) = (∑ i,α i) • tprod ℂ x := by
  rw [additiveMap_tprod,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hA i,(tprod ℂ).map_update_smul,Function.update_eq_self, RingHom.id_apply]

/-- A weighted permutation sum satisfies the exact single-slot Leibniz formula. -/
theorem additiveMap_sum_permuted_tprod (A : H →ₗ[ℂ] H) (x : ι → H)
    (w : Equiv.Perm ι → ℂ) :
    additiveMap A (∑ σ : Equiv.Perm ι,w σ • tprod ℂ (x ∘ σ)) =
      ∑ j : ι, ∑ σ : Equiv.Perm ι,
        w σ • tprod ℂ ((Function.update x j (A (x j))) ∘ σ) := by
  simp only [map_sum,map_smul,additiveMap_tprod,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Fintype.sum_equiv σ
  intro j
  congr 2
  exact (Function.update_comp_eq_of_injective x σ.injective j (A (x (σ j)))).symm

/-- The additive map obeys the full normalized symmetric Leibniz identity. -/
theorem additiveMap_normalizedSymmetricTensor (A : H →ₗ[ℂ] H) (x : ι → H) :
    additiveMap A (normalizedSymmetricTensor ι H x) =
      ∑ j : ι, normalizedSymmetricTensor ι H (Function.update x j (A (x j))) := by
  simp only [normalizedSymmetricTensor_apply,map_smul]
  have h := additiveMap_sum_permuted_tprod A x (fun _ => 1)
  simp only [Function.comp_def,one_smul] at h
  rw [h,Finset.smul_sum]

/-- The additive map obeys the full normalized alternating Leibniz identity. -/
theorem additiveMap_normalizedAlternatingTensor (A : H →ₗ[ℂ] H) (x : ι → H) :
    additiveMap A (normalizedAlternatingTensor ι H x) =
      ∑ j : ι, normalizedAlternatingTensor ι H (Function.update x j (A (x j))) := by
  simp only [normalizedAlternatingTensor_apply,map_smul]
  have h := additiveMap_sum_permuted_tprod A x (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ))
  simp only [Function.comp_def] at h
  rw [h,Finset.smul_sum]

end Algebra
end PiTensorProduct
