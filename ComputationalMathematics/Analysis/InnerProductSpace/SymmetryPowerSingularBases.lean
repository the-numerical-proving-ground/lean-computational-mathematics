/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.SingularDecomposition
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions

/-!
# Complete singular bases for symmetry restrictions

Full singular bases of a factor operator lift to complete singular bases of its actual exterior and symmetric tensor restrictions. Strict and nondecreasing label tuples retain every product once, with the prescribed multiplicity normalization in the symmetric basis. The resulting full intrinsic singular-value multisets include zero coefficients, empty factor spaces and exterior degrees above the dimension.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [Fintype α] [LinearOrder α]
variable (k : ℕ)
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace
private local instance : FiniteDimensional ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
  NumStability.FiniteCoreOperators.tensorFiniteDimensional

set_option backward.isDefEq.respectTransparency false in
/-- A complete diagonal factor action lifts to the complete exterior bases. -/
theorem exteriorTensorMap_orthonormalBasis_action (A : H →ₗ[ℂ] H)
    (q w : OrthonormalBasis α ℂ H) (s : α → ℂ)
    (hA : ∀ j, A (q j) = s j • w j) (I : {f : Fin k → α // StrictMono f}) :
    exteriorTensorMap A (exteriorTensorOrthonormalBasis q k I) =
      (∏ j, s (I.val j)) • exteriorTensorOrthonormalBasis w k I := by
  apply Subtype.ext
  simp only [coe_exteriorTensorMap,SetLike.val_smul,
    exteriorTensorOrthonormalBasis_apply,map_normalizedAlternatingTensor]
  rw [show (fun j => A (q (I.val j))) = (fun j => s (I.val j) • w (I.val j)) from
    funext (fun j => hA (I.val j))]
  exact (normalizedAlternatingTensor (Fin k) H).toMultilinearMap.map_smul_univ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric multiplicity coefficient is unchanged by the full diagonal factor action. -/
theorem symmetricTensorMap_orthonormalBasis_action (A : H →ₗ[ℂ] H)
    (q w : OrthonormalBasis α ℂ H) (s : α → ℂ)
    (hA : ∀ j, A (q j) = s j • w j) (I : {f : Fin k → α // Monotone f}) :
    symmetricTensorMap A (symmetricTensorOrthonormalBasis q k I) =
      (∏ j, s (I.val j)) • symmetricTensorOrthonormalBasis w k I := by
  apply Subtype.ext
  simp only [coe_symmetricTensorMap,SetLike.val_smul,
    symmetricTensorOrthonormalBasis_apply,map_smul,map_normalizedSymmetricTensor]
  rw [show (fun j => A (q (I.val j))) = (fun j => s (I.val j) • w (I.val j)) from
    funext (fun j => hA (I.val j))]
  rw [(normalizedSymmetricTensor (Fin k) H).map_smul_univ]
  exact smul_comm _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every supplied complete nonnegative factor SVD gives the entire exterior singular multiset. -/
theorem exteriorTensorMap_singularValue_multiset (A : H →ₗ[ℂ] H)
    (q w : OrthonormalBasis α ℂ H) (s : α → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hA : ∀ j, A (q j) = (s j : ℂ) • w j) :
    Finset.univ.val.map (NumStability.linearMapSingularValue (exteriorTensorMap (ι := Fin k) A)) =
      Finset.univ.val.map (fun I : {f : Fin k → α // StrictMono f} => ∏ j, s (I.val j)) := by
  apply NumStability.singularValue_multiset_eq_of_singular_bases _
    (exteriorTensorOrthonormalBasis q k) (exteriorTensorOrthonormalBasis w k)
  · exact fun I => Finset.prod_nonneg (fun j _ => hs (I.val j))
  · intro I
    simpa only [Complex.ofReal_prod] using
      exteriorTensorMap_orthonormalBasis_action k A q w (fun j => (s j : ℂ)) hA I

set_option backward.isDefEq.respectTransparency false in
/-- Every supplied complete nonnegative factor SVD gives the entire symmetric singular multiset. -/
theorem symmetricTensorMap_singularValue_multiset (A : H →ₗ[ℂ] H)
    (q w : OrthonormalBasis α ℂ H) (s : α → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hA : ∀ j, A (q j) = (s j : ℂ) • w j) :
    Finset.univ.val.map (NumStability.linearMapSingularValue (symmetricTensorMap (ι := Fin k) A)) =
      Finset.univ.val.map (fun I : {f : Fin k → α // Monotone f} => ∏ j, s (I.val j)) := by
  apply NumStability.singularValue_multiset_eq_of_singular_bases _
    (symmetricTensorOrthonormalBasis q k) (symmetricTensorOrthonormalBasis w k)
  · exact fun I => Finset.prod_nonneg (fun j _ => hs (I.val j))
  · intro I
    simpa only [Complex.ofReal_prod] using
      symmetricTensorMap_orthonormalBasis_action k A q w (fun j => (s j : ℂ)) hA I

set_option backward.isDefEq.respectTransparency false in
/-- The full exterior singular multiset is the family of strict-index products of intrinsic values. -/
theorem exteriorTensorMap_intrinsic_singularValue_multiset (A : H →ₗ[ℂ] H) :
    Finset.univ.val.map (NumStability.linearMapSingularValue (exteriorTensorMap (ι := Fin k) A)) =
      Finset.univ.val.map (fun I : {f : Fin k → Fin (Module.finrank ℂ H) // StrictMono f} =>
        ∏ j, NumStability.linearMapSingularValue A (I.val j)) := by
  obtain ⟨q,w,h⟩ := NumStability.exists_orthonormalBases_apply_eq_singularValue A
  exact exteriorTensorMap_singularValue_multiset k A q w
    (NumStability.linearMapSingularValue A) (NumStability.linearMapSingularValue_nonneg A) h

set_option backward.isDefEq.respectTransparency false in
/-- The full symmetric singular multiset counts every nondecreasing intrinsic product. -/
theorem symmetricTensorMap_intrinsic_singularValue_multiset (A : H →ₗ[ℂ] H) :
    Finset.univ.val.map (NumStability.linearMapSingularValue (symmetricTensorMap (ι := Fin k) A)) =
      Finset.univ.val.map (fun I : {f : Fin k → Fin (Module.finrank ℂ H) // Monotone f} =>
        ∏ j, NumStability.linearMapSingularValue A (I.val j)) := by
  obtain ⟨q,w,h⟩ := NumStability.exists_orthonormalBases_apply_eq_singularValue A
  exact symmetricTensorMap_singularValue_multiset k A q w
    (NumStability.linearMapSingularValue A) (NumStability.linearMapSingularValue_nonneg A) h

set_option backward.isDefEq.respectTransparency false in
/-- Every operator has complete exterior singular bases with the full strict-product diagonal. -/
theorem exists_exteriorTensorMap_singular_bases (A : H →ₗ[ℂ] H) :
    ∃ q w : OrthonormalBasis
      {f : Fin k → Fin (Module.finrank ℂ H) // StrictMono f} ℂ
      (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))),
      ∀ I, exteriorTensorMap A (q I) =
        ((∏ j, NumStability.linearMapSingularValue A (I.val j) : ℝ) : ℂ) • w I := by
  obtain ⟨q,w,h⟩ := NumStability.exists_orthonormalBases_apply_eq_singularValue A
  refine ⟨exteriorTensorOrthonormalBasis q k, exteriorTensorOrthonormalBasis w k,fun I => ?_⟩
  simpa only [Complex.ofReal_prod] using
    exteriorTensorMap_orthonormalBasis_action k A q w _ h I

set_option backward.isDefEq.respectTransparency false in
/-- Every operator has complete symmetric singular bases with the full repeated-index diagonal. -/
theorem exists_symmetricTensorMap_singular_bases (A : H →ₗ[ℂ] H) :
    ∃ q w : OrthonormalBasis
      {f : Fin k → Fin (Module.finrank ℂ H) // Monotone f} ℂ
      (Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin k) H))),
      ∀ I, symmetricTensorMap A (q I) =
        ((∏ j, NumStability.linearMapSingularValue A (I.val j) : ℝ) : ℂ) • w I := by
  obtain ⟨q,w,h⟩ := NumStability.exists_orthonormalBases_apply_eq_singularValue A
  refine ⟨symmetricTensorOrthonormalBasis q k, symmetricTensorOrthonormalBasis w k,fun I => ?_⟩
  simpa only [Complex.ofReal_prod] using
    symmetricTensorMap_orthonormalBasis_action k A q w _ h I

end PiTensorProduct
