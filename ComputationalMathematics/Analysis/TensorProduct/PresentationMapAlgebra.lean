/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.PresentationMap
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Composition and inversion on the free-module tensor presentation

The induced quotient map preserves composition and identities. For invertible
factor endomorphisms its inverse is induced by the two factor inverses.
-/

set_option autoImplicit false

noncomputable section

namespace NumStability.TensorPresentation

variable {R M N M' N' M'' N'' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup M''] [Module R M''] [AddCommGroup N''] [Module R N'']

/-- Composing induced quotient maps composes the two factor maps. -/
theorem map_comp (A : M' →ₗ[R] M'') (B : N' →ₗ[R] N'')
    (C : M →ₗ[R] M') (D : N →ₗ[R] N') :
    (map A B).comp (map C D) = map (A.comp C) (B.comp D) := by
  apply map_unique
  intro x y
  simp only [LinearMap.comp_apply, map_symbol]

/-- The two identity maps induce the identity on the literal quotient. -/
theorem map_id :
    map (LinearMap.id : M →ₗ[R] M) (LinearMap.id : N →ₗ[R] N) =
      (LinearMap.id : Space R M N →ₗ[R] Space R M N) := by
  symm
  apply map_unique
  intro x y
  simp only [LinearMap.id_apply]

/-- The induced map of given two-sided factor inverses is a two-sided inverse
on the full quotient. No nonzero-space assumption is needed. -/
theorem map_inverse (A Ainv : M →ₗ[R] M) (B Binv : N →ₗ[R] N)
    (hA : A.comp Ainv = LinearMap.id) (hAinv : Ainv.comp A = LinearMap.id)
    (hB : B.comp Binv = LinearMap.id) (hBinv : Binv.comp B = LinearMap.id) :
    (map A B).comp (map Ainv Binv) = LinearMap.id ∧
      (map Ainv Binv).comp (map A B) = LinearMap.id := by
  constructor
  · rw [map_comp, hA, hB, map_id]
  · rw [map_comp, hAinv, hBinv, map_id]

/-- Invertibility of the two factors gives invertibility of their induced
endomorphism on the literal quotient. -/
theorem isUnit_map (A : Module.End R M) (B : Module.End R N) (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (map A B : Module.End R (Space R M N)) := by
  obtain ⟨U, rfl⟩ := hA
  obtain ⟨V, rfl⟩ := hB
  have h := map_inverse (U : Module.End R M) (↑U⁻¹ : Module.End R M)
    (V : Module.End R N) (↑V⁻¹ : Module.End R N)
    (Units.mul_inv U) (Units.inv_mul U) (Units.mul_inv V) (Units.inv_mul V)
  exact ⟨{ val := map (↑U) (↑V), inv := map (↑U⁻¹) (↑V⁻¹), val_inv := h.1, inv_val := h.2 }, rfl⟩

/-- The actual quotient map agrees with the ordinary tensor-product map under
the fixed equivalence on the entire carrier. -/
theorem canonicalEquiv_map_apply (A : M →ₗ[R] M') (B : N →ₗ[R] N') (z : Space R M N) :
    canonicalEquiv R M' N' (map A B z) =
      TensorProduct.map A B (canonicalEquiv R M N z) := by
  have h := map_unique A B
    ((canonicalEquiv R M' N').symm.toLinearMap.comp
      ((TensorProduct.map A B).comp (canonicalEquiv R M N).toLinearMap)) (by
        intro x y
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, canonicalEquiv_symbol,
          TensorProduct.map_tmul, canonicalEquiv_symm_tmul])
  rw [← h]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end NumStability.TensorPresentation
