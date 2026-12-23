/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.PiNonzero
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Invertibility of factorwise maps on an indexed tensor product

A family of two-sided inverses induces the two-sided inverse on the whole
tensor quotient. If all factors are nonzero, tensor invertibility forces
injectivity of each factor map and hence invertibility in finite dimension.
A zero factor makes the tensor quotient zero regardless of the other maps.
-/

set_option autoImplicit false

namespace NumStability

variable {ι K : Type*} [Field K] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- The given factor inverses induce the actual two-sided inverse and its pure-tensor action. -/
theorem piTensorProduct_map_inverse (A B : ∀ i, M i →ₗ[K] M i)
    (hAB : ∀ i, (A i).comp (B i) = LinearMap.id)
    (hBA : ∀ i, (B i).comp (A i) = LinearMap.id) :
    IsUnit (PiTensorProduct.map A) ∧
      (PiTensorProduct.map A).comp (PiTensorProduct.map B) = LinearMap.id ∧
      (PiTensorProduct.map B).comp (PiTensorProduct.map A) = LinearMap.id ∧
      (∀ x : ∀ i, M i,
        PiTensorProduct.map B (PiTensorProduct.tprod K x) =
          PiTensorProduct.tprod K (fun i => B i (x i))) := by
  have tensorComp (S T : ∀ i, M i →ₗ[K] M i)
      (h : ∀ i, (S i).comp (T i) = LinearMap.id) :
      (PiTensorProduct.map S).comp (PiTensorProduct.map T) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp, funext h, PiTensorProduct.map_id]
  have hab := tensorComp A B hAB
  have hba := tensorComp B A hBA
  exact ⟨⟨⟨PiTensorProduct.map A, PiTensorProduct.map B, hab, hba⟩, rfl⟩, hab, hba,
    PiTensorProduct.map_tprod B⟩

/-- Invertible factor endomorphisms give an invertible map on the full tensor quotient. -/
theorem piTensorProduct_map_isUnit (A : ∀ i, M i →ₗ[K] M i)
    (hA : ∀ i, IsUnit (A i)) : IsUnit (PiTensorProduct.map A) :=
  (Pi.isUnit_iff.mpr hA).map PiTensorProduct.mapMonoidHom

/-- The inverse of the tensor unit is exactly the tensor map of the factor inverses. -/
theorem piTensorProduct_map_unit_inv (A : ∀ i, M i →ₗ[K] M i)
    (hA : ∀ i, IsUnit (A i)) (hT : IsUnit (PiTensorProduct.map A)) :
    (↑(hT.unit⁻¹) : Module.End K (PiTensorProduct K M)) =
      PiTensorProduct.map (fun i => ↑((hA i).unit⁻¹)) := by
  let h : IsUnit A := Pi.isUnit_iff.mpr hA
  have heq : Units.map PiTensorProduct.mapMonoidHom h.unit = hT.unit := by
    apply Units.ext
    rw [Units.coe_map, h.unit_spec, hT.unit_spec]
    rfl
  rw [← heq, Units.coe_map_inv]
  exact congrArg PiTensorProduct.map (funext fun i => h.val_inv_apply i)

/-- For nonzero finite-dimensional factors, the tensor map is a unit exactly when all factors are. -/
theorem piTensorProduct_map_isUnit_iff [Fintype ι] [∀ i, FiniteDimensional K (M i)]
    (hM : ∀ i, Nontrivial (M i)) (A : ∀ i, M i →ₗ[K] M i) :
    IsUnit (PiTensorProduct.map A) ↔ ∀ i, IsUnit (A i) := by
  classical
  refine ⟨?_, piTensorProduct_map_isUnit A⟩
  intro hA i
  have hTensor := ((Module.End.isUnit_iff (PiTensorProduct.map A)).mp hA).1
  have exists_nonzero (j : ι) : ∃ y : M j, y ≠ 0 := by
    let := hM j
    exact exists_ne (0 : M j)
  choose u hu using exists_nonzero
  have hi : Function.Injective (A i) := by
    apply (injective_iff_map_eq_zero (A i)).mpr
    intro x hx
    by_contra hnx
    let v := Function.update u i x
    have hv (j : ι) : v j ≠ 0 := by
      by_cases hj : j = i
      · subst j
        simpa only [v, Function.update_self] using hnx
      · simpa only [v, Function.update_of_ne hj] using hu j
    have hzero : PiTensorProduct.map A (PiTensorProduct.tprod K v) = 0 := by
      rw [PiTensorProduct.map_tprod]
      apply (PiTensorProduct.tprod K).map_coord_zero i
      simpa only [v, Function.update_self] using hx
    exact piTensorProduct_tprod_ne_zero v hv (hTensor (hzero.trans (map_zero _).symm))
  exact (Module.End.isUnit_iff _).mpr ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- A zero factor makes every factorwise map invertible on the zero tensor quotient. -/
theorem piTensorProduct_map_isUnit_of_subsingleton_factor (i : ι) [Subsingleton (M i)]
    (A : ∀ j, M j →ₗ[K] M j) : IsUnit (PiTensorProduct.map A) := by
  have hzero (t : PiTensorProduct K M) : t = 0 := by
    classical
    induction t using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      rw [(PiTensorProduct.tprod K).map_coord_zero i (Subsingleton.elim (x i) 0), smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  let : Subsingleton (PiTensorProduct K M) := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  rw [Subsingleton.elim (PiTensorProduct.map A) 1]
  exact isUnit_one

end NumStability
