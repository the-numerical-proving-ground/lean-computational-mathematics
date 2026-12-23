/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions

/-!
# Composition and inverses on normalized tensor spans

The actual exterior and symmetric restrictions preserve composition and identity maps. Genuine factor equivalences induce equivalences of the full normalized spans, with the prescribed inverse restrictions. Two-sided factor inverse data therefore construct unique two-sided inverses on those same subspaces, including empty spaces and arbitrary finite factor index sets.
-/

set_option autoImplicit false
noncomputable section
namespace PiTensorProduct
variable {ι H K L : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup L] [Module ℂ L]

/-- Restricting a composite preserves the original order of exterior operators. -/
theorem exteriorTensorMap_comp (A : K →ₗ[ℂ] L) (B : H →ₗ[ℂ] K) :
    exteriorTensorMap (ι := ι) (A.comp B) = (exteriorTensorMap A).comp (exteriorTensorMap B) := by
  apply LinearMap.ext_on_range span_normalizedExteriorVector
  intro x
  simp only [exteriorTensorMap_vector, LinearMap.comp_apply]

/-- Restricting a composite preserves the original order of symmetric operators. -/
theorem symmetricTensorMap_comp (A : K →ₗ[ℂ] L) (B : H →ₗ[ℂ] K) :
    symmetricTensorMap (ι := ι) (A.comp B) = (symmetricTensorMap A).comp (symmetricTensorMap B) := by
  apply LinearMap.ext_on_range span_normalizedSymmetricVector
  intro x
  simp only [symmetricTensorMap_vector, LinearMap.comp_apply]

/-- The identity induces the identity on the whole exterior span. -/
@[simp] theorem exteriorTensorMap_id :
    exteriorTensorMap (ι := ι) (LinearMap.id : H →ₗ[ℂ] H) = LinearMap.id := by
  apply LinearMap.ext_on_range span_normalizedExteriorVector
  intro x
  simp only [exteriorTensorMap_vector, LinearMap.id_apply]

/-- The identity induces the identity on the whole symmetric span. -/
@[simp] theorem symmetricTensorMap_id :
    symmetricTensorMap (ι := ι) (LinearMap.id : H →ₗ[ℂ] H) = LinearMap.id := by
  apply LinearMap.ext_on_range span_normalizedSymmetricVector
  intro x
  simp only [symmetricTensorMap_vector, LinearMap.id_apply]

/-- The induced exterior equivalence has exactly the prescribed restriction as its forward map. -/
@[simp] theorem exteriorTensorEquiv_toLinearMap (e : H ≃ₗ[ℂ] K) :
    (exteriorTensorEquiv (ι := ι) e).toLinearMap = exteriorTensorMap e.toLinearMap := rfl

/-- The induced symmetric equivalence has exactly the prescribed restriction as its forward map. -/
@[simp] theorem symmetricTensorEquiv_toLinearMap (e : H ≃ₗ[ℂ] K) :
    (symmetricTensorEquiv (ι := ι) e).toLinearMap = symmetricTensorMap e.toLinearMap := rfl

/-- The actual inverse exterior equivalence is the restriction of the factor inverse. -/
@[simp] theorem exteriorTensorEquiv_symm_toLinearMap (e : H ≃ₗ[ℂ] K) :
    (exteriorTensorEquiv (ι := ι) e).symm.toLinearMap = exteriorTensorMap e.symm.toLinearMap := rfl

/-- The actual inverse symmetric equivalence is the restriction of the factor inverse. -/
@[simp] theorem symmetricTensorEquiv_symm_toLinearMap (e : H ≃ₗ[ℂ] K) :
    (symmetricTensorEquiv (ι := ι) e).symm.toLinearMap = symmetricTensorMap e.symm.toLinearMap := rfl

/-- Exterior equivalences preserve inverse equivalences on the whole spaces. -/
@[simp] theorem exteriorTensorEquiv_symm (e : H ≃ₗ[ℂ] K) :
    exteriorTensorEquiv (ι := ι) e.symm = (exteriorTensorEquiv e).symm := by
  apply LinearEquiv.toLinearMap_injective
  rfl

/-- Symmetric equivalences preserve inverse equivalences on the whole spaces. -/
@[simp] theorem symmetricTensorEquiv_symm (e : H ≃ₗ[ℂ] K) :
    symmetricTensorEquiv (ι := ι) e.symm = (symmetricTensorEquiv e).symm := by
  apply LinearEquiv.toLinearMap_injective
  rfl

/-- Exterior equivalences preserve composition in the same factor order. -/
theorem exteriorTensorEquiv_trans (e : H ≃ₗ[ℂ] K) (f : K ≃ₗ[ℂ] L) :
    exteriorTensorEquiv (ι := ι) (e.trans f) = (exteriorTensorEquiv e).trans (exteriorTensorEquiv f) := by
  apply LinearEquiv.toLinearMap_injective
  exact exteriorTensorMap_comp f.toLinearMap e.toLinearMap

/-- Symmetric equivalences preserve composition in the same factor order. -/
theorem symmetricTensorEquiv_trans (e : H ≃ₗ[ℂ] K) (f : K ≃ₗ[ℂ] L) :
    symmetricTensorEquiv (ι := ι) (e.trans f) = (symmetricTensorEquiv e).trans (symmetricTensorEquiv f) := by
  apply LinearEquiv.toLinearMap_injective
  exact symmetricTensorMap_comp f.toLinearMap e.toLinearMap

/-- The exterior equivalence of the factor identity is the actual identity equivalence. -/
@[simp] theorem exteriorTensorEquiv_refl :
    exteriorTensorEquiv (ι := ι) (LinearEquiv.refl ℂ H) = LinearEquiv.refl ℂ _ := by
  apply LinearEquiv.toLinearMap_injective
  exact exteriorTensorMap_id

/-- The symmetric equivalence of the factor identity is the actual identity equivalence. -/
@[simp] theorem symmetricTensorEquiv_refl :
    symmetricTensorEquiv (ι := ι) (LinearEquiv.refl ℂ H) = LinearEquiv.refl ℂ _ := by
  apply LinearEquiv.toLinearMap_injective
  exact symmetricTensorMap_id

/-- Every bijective factor map gives a bijection of the actual full exterior spans. -/
theorem exteriorTensorMap_bijective (A : H →ₗ[ℂ] K) (hA : Function.Bijective A) :
    Function.Bijective (exteriorTensorMap (ι := ι) A) :=
  (exteriorTensorEquiv (ι := ι) (LinearEquiv.ofBijective A hA)).bijective

/-- Every bijective factor map gives a bijection of the actual full symmetric spans. -/
theorem symmetricTensorMap_bijective (A : H →ₗ[ℂ] K) (hA : Function.Bijective A) :
    Function.Bijective (symmetricTensorMap (ι := ι) A) :=
  (symmetricTensorEquiv (ι := ι) (LinearEquiv.ofBijective A hA)).bijective

/-- Both actual exterior restrictions are inverses whenever both factor compositions are identities. -/
theorem exteriorTensorMap_inverse (A : H →ₗ[ℂ] K) (B : K →ₗ[ℂ] H)
    (hAB : A.comp B = LinearMap.id) (hBA : B.comp A = LinearMap.id) :
    (exteriorTensorMap (ι := ι) A).comp (exteriorTensorMap B) = LinearMap.id ∧
      (exteriorTensorMap (ι := ι) B).comp (exteriorTensorMap A) = LinearMap.id := by
  constructor
  · rw [← exteriorTensorMap_comp, hAB, exteriorTensorMap_id]
  · rw [← exteriorTensorMap_comp, hBA, exteriorTensorMap_id]

/-- Both actual symmetric restrictions are inverses whenever both factor compositions are identities. -/
theorem symmetricTensorMap_inverse (A : H →ₗ[ℂ] K) (B : K →ₗ[ℂ] H)
    (hAB : A.comp B = LinearMap.id) (hBA : B.comp A = LinearMap.id) :
    (symmetricTensorMap (ι := ι) A).comp (symmetricTensorMap B) = LinearMap.id ∧
      (symmetricTensorMap (ι := ι) B).comp (symmetricTensorMap A) = LinearMap.id := by
  constructor
  · rw [← symmetricTensorMap_comp, hAB, symmetricTensorMap_id]
  · rw [← symmetricTensorMap_comp, hBA, symmetricTensorMap_id]

/-- The prescribed exterior restriction is the unique actual two-sided inverse. -/
theorem exteriorTensorMap_existsUnique_inverse (A : H →ₗ[ℂ] K) (B : K →ₗ[ℂ] H)
    (hAB : A.comp B = LinearMap.id) (hBA : B.comp A = LinearMap.id) :
    ∃! Q : Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι K)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H)),
      (exteriorTensorMap A).comp Q = LinearMap.id ∧ Q.comp (exteriorTensorMap A) = LinearMap.id := by
  have h := exteriorTensorMap_inverse (ι := ι) A B hAB hBA
  refine ⟨exteriorTensorMap B, h, ?_⟩
  intro Q hQ
  calc Q = Q.comp LinearMap.id := (LinearMap.comp_id _).symm
       _ = Q.comp ((exteriorTensorMap A).comp (exteriorTensorMap B)) := by rw [h.1]
       _ = (Q.comp (exteriorTensorMap A)).comp (exteriorTensorMap B) :=
         (LinearMap.comp_assoc _ _ _).symm
       _ = exteriorTensorMap B := by rw [hQ.2, LinearMap.id_comp]

/-- The prescribed symmetric restriction is the unique actual two-sided inverse. -/
theorem symmetricTensorMap_existsUnique_inverse (A : H →ₗ[ℂ] K) (B : K →ₗ[ℂ] H)
    (hAB : A.comp B = LinearMap.id) (hBA : B.comp A = LinearMap.id) :
    ∃! Q : Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι K)) →ₗ[ℂ]
      Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H)),
      (symmetricTensorMap A).comp Q = LinearMap.id ∧ Q.comp (symmetricTensorMap A) = LinearMap.id := by
  have h := symmetricTensorMap_inverse (ι := ι) A B hAB hBA
  refine ⟨symmetricTensorMap B, h, ?_⟩
  intro Q hQ
  calc Q = Q.comp LinearMap.id := (LinearMap.comp_id _).symm
       _ = Q.comp ((symmetricTensorMap A).comp (symmetricTensorMap B)) := by rw [h.1]
       _ = (Q.comp (symmetricTensorMap A)).comp (symmetricTensorMap B) :=
         (LinearMap.comp_assoc _ _ _).symm
       _ = symmetricTensorMap B := by rw [hQ.2, LinearMap.id_comp]

end PiTensorProduct
