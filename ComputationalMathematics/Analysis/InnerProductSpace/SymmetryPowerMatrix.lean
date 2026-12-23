/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorBasis
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import Mathlib.LinearAlgebra.Determinant

/-!
# Matrices of the full exterior and symmetric restrictions

Every supplied orthonormal basis determines complete normalized bases of the actual exterior and symmetric tensor spans. Their full matrix entries are respectively minors and multiplicity-scaled permanents of the original coordinate matrix. The top exterior restriction acts by the intrinsic determinant, while the permanent occupies the specified identity-tuple diagonal entry of the symmetric restriction.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace PiTensorProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] {n : ℕ}
variable (k : ℕ)
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace

/-- The coordinate of an operator in an orthonormal basis is its prescribed pairing. -/
theorem toMatrix_orthonormalBasis_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : OrthonormalBasis ι ℂ V) (A : V →ₗ[ℂ] V) (i j : ι) :
    LinearMap.toMatrix q.toBasis q.toBasis A i j = inner ℂ (q i) (A (q j)) := by
  rw [LinearMap.toMatrix_apply,q.coe_toBasis_repr_apply,q.repr_apply_apply,q.coe_toBasis]

set_option backward.isDefEq.respectTransparency false in
/-- Every entry of the full exterior restriction is the corresponding minor. -/
theorem toMatrix_exteriorTensorMap (A : H →ₗ[ℂ] H)
    (q : OrthonormalBasis (Fin n) ℂ H)
    (I J : {f : Fin k → Fin n // StrictMono f}) :
    LinearMap.toMatrix (exteriorTensorOrthonormalBasis q k).toBasis
      (exteriorTensorOrthonormalBasis q k).toBasis (exteriorTensorMap A) I J =
      Matrix.det ((LinearMap.toMatrix q.toBasis q.toBasis A).submatrix I.val J.val) := by
  classical
  rw [toMatrix_orthonormalBasis_apply]
  change inner ℂ (exteriorTensorOrthonormalBasis q k I : PiTensorProduct ℂ (fun _ : Fin k => H))
    (map (fun _ : Fin k => A) (exteriorTensorOrthonormalBasis q k J)) = _
  rw [exteriorTensorOrthonormalBasis_apply,exteriorTensorOrthonormalBasis_apply,
    map_normalizedAlternatingTensor]
  have hp := inner_normalized_alternatization_tprod_eq_det
    (fun j => q (I.val j)) (fun j => A (q (J.val j)))
  change inner ℂ (normalizedAlternatingTensor (Fin k) H (fun j => q (I.val j)))
    (normalizedAlternatingTensor (Fin k) H (fun j => A (q (J.val j)))) = _ at hp
  rw [hp]
  congr 1
  funext i j
  exact (toMatrix_orthonormalBasis_apply q A (I.val i) (J.val j)).symm

/-- The exact repetition-factorial product for a label tuple. -/
def tupleMultiplicity (f : Fin k → Fin n) : ℕ :=
  ∏ a : Fin n, Nat.factorial (Fintype.card {i // f i = a})

set_option backward.isDefEq.respectTransparency false in
/-- Every symmetric entry retains both multiplicity normalizations. -/
theorem toMatrix_symmetricTensorMap (A : H →ₗ[ℂ] H)
    (q : OrthonormalBasis (Fin n) ℂ H)
    (I J : {f : Fin k → Fin n // Monotone f}) :
    LinearMap.toMatrix (symmetricTensorOrthonormalBasis q k).toBasis
      (symmetricTensorOrthonormalBasis q k).toBasis (symmetricTensorMap A) I J =
      ((Real.sqrt ((tupleMultiplicity k I.val * tupleMultiplicity k J.val : ℕ) : ℝ))⁻¹ : ℂ) *
        Matrix.permanent ((LinearMap.toMatrix q.toBasis q.toBasis A).submatrix I.val J.val) := by
  classical
  rw [toMatrix_orthonormalBasis_apply]
  change inner ℂ (symmetricTensorOrthonormalBasis q k I : PiTensorProduct ℂ (fun _ : Fin k => H))
    (map (fun _ : Fin k => A) (symmetricTensorOrthonormalBasis q k J)) = _
  rw [symmetricTensorOrthonormalBasis_apply,symmetricTensorOrthonormalBasis_apply,
    map_smul,map_normalizedSymmetricTensor,inner_smul_left,inner_smul_right]
  have hp : inner ℂ (normalizedSymmetricTensor (Fin k) H (fun j => q (I.val j)))
      (normalizedSymmetricTensor (Fin k) H (fun j => A (q (J.val j)))) =
      Matrix.permanent (fun i j => inner ℂ (q (I.val i)) (A (q (J.val j)))) := by
    simpa only [normalizedSymmetricTensor_apply,Fintype.card_fin] using
      inner_normalized_sum_permuted_tprod_eq_permanent
        (fun j => q (I.val j)) (fun j => A (q (J.val j)))
  rw [hp]
  simp_rw [←toMatrix_orthonormalBasis_apply q A]
  rw [←mul_assoc,Complex.conj_ofReal]
  congr 1
  change (((Real.sqrt (tupleMultiplicity k I.val : ℝ))⁻¹ : ℝ) : ℂ) *
    (((Real.sqrt (tupleMultiplicity k J.val : ℝ))⁻¹ : ℝ) : ℂ) = _
  rw [←Complex.ofReal_mul,←mul_inv,←Real.sqrt_mul (Nat.cast_nonneg _),Nat.cast_mul]
  simp only [Complex.ofReal_inv]

/-- The only strictly increasing self tuple of a finite ordered set is its identity. -/
theorem strictMono_fin_self_eq_id {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) : f = id := by
  apply (hf.range_inj_of_wellFoundedLT strictMono_id).mp
  rw [(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective,rfl⟩ |>.surjective.range_eq]
  exact Set.range_id.symm

set_option backward.isDefEq.respectTransparency false in
/-- The full top exterior span has dimension one, including the separate nullary convention. -/
theorem finrank_top_exteriorSpan (q : OrthonormalBasis (Fin n) ℂ H) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin n) H))) = 1 := by
  rw [finrank_span_normalizedAlternatingTensor q n,Fintype.card_fin,Nat.choose_self]

set_option backward.isDefEq.respectTransparency false in
/-- The entire top exterior operator is determinant scalar multiplication. -/
theorem exteriorTensorMap_top (A : H →ₗ[ℂ] H) (q : OrthonormalBasis (Fin n) ℂ H) :
    exteriorTensorMap (ι := Fin n) A = LinearMap.det A • LinearMap.id := by
  classical
  apply (LinearMap.toMatrix (exteriorTensorOrthonormalBasis q n).toBasis
    (exteriorTensorOrthonormalBasis q n).toBasis).injective
  rw [map_smul,LinearMap.toMatrix_id]
  ext I J
  have hI := strictMono_fin_self_eq_id I.val I.prop
  have hJ := strictMono_fin_self_eq_id J.val J.prop
  have hIJ : I = J := Subtype.ext (hI.trans hJ.symm)
  rw [toMatrix_exteriorTensorMap]
  simp only [hI,hJ,Matrix.submatrix_id_id]
  rw [←LinearMap.det_toMatrix q.toBasis A]
  simp [hIJ]

/-- Every label occurs once in the complete identity tuple. -/
@[simp] theorem tupleMultiplicity_id (n : ℕ) : tupleMultiplicity n (id : Fin n → Fin n) = 1 := by
  classical
  simp [tupleMultiplicity]

set_option backward.isDefEq.respectTransparency false in
/-- The identity-tuple symmetric diagonal is the permanent in the supplied basis. -/
theorem toMatrix_symmetricTensorMap_identity (A : H →ₗ[ℂ] H)
    (q : OrthonormalBasis (Fin n) ℂ H) :
    LinearMap.toMatrix (symmetricTensorOrthonormalBasis q n).toBasis
      (symmetricTensorOrthonormalBasis q n).toBasis (symmetricTensorMap A)
      ⟨id,monotone_id⟩ ⟨id,monotone_id⟩ =
      Matrix.permanent (LinearMap.toMatrix q.toBasis q.toBasis A) := by
  rw [toMatrix_symmetricTensorMap]
  simp

end PiTensorProduct
