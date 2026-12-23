/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorBasis
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions

/-!
# Canonical algebraic coordinates of the normalized tensor spans

The algebraic coordinate basis is the underlying basis of the complete tensor
orthonormal basis on the corresponding span. Its coordinate equivalence is
uniquely characterized by the unit coordinates of the prescribed normalized
vectors. No tensor norm instances are required at the call site.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] {n : ℕ}

/-- The prescribed exterior coordinate vector in the full arbitrary-vector span. -/
def exteriorBasisVector (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ)
    (I : {f : Fin k → Fin n // StrictMono f}) :=
  normalizedExteriorVector (fun i => q (I.val i))

/-- The prescribed multiplicity-normalized symmetric coordinate vector. -/
def symmetricBasisVector (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ)
    (I : {f : Fin k → Fin n // Monotone f}) :=
  (((Real.sqrt ((∏ a : Fin n, Nat.factorial (Fintype.card {i // I.val i = a}) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
    normalizedSymmetricVector (fun i => q (I.val i))

set_option backward.isDefEq.respectTransparency false in
/-- The underlying ordinary basis of the complete exterior tensor ONB. -/
def exteriorCoordinateBasis (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ) :
    Module.Basis {f : Fin k → Fin n // StrictMono f} ℂ
      (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))) := by
  letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
  letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
  letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
  letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace
  exact (exteriorTensorOrthonormalBasis q k).toBasis

/-- The unique actual exterior coordinate map, with no coordinate callback. -/
def exteriorCoordinates (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ) :
    (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))) ≃ₗ[ℂ]
      ({f : Fin k → Fin n // StrictMono f} → ℂ) :=
  (exteriorCoordinateBasis q k).equivFun

set_option backward.isDefEq.respectTransparency false in
/-- The underlying ordinary basis of the complete symmetric tensor ONB. -/
def symmetricCoordinateBasis (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ) :
    Module.Basis {f : Fin k → Fin n // Monotone f} ℂ
      (Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin k) H))) := by
  letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
  letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
  letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
  letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace
  exact (symmetricTensorOrthonormalBasis q k).toBasis

/-- The unique actual symmetric coordinate map, with no coordinate callback. -/
def symmetricCoordinates (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ) :
    (Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin k) H))) ≃ₗ[ℂ]
      ({f : Fin k → Fin n // Monotone f} → ℂ) :=
  (symmetricCoordinateBasis q k).equivFun

section Correspondence
variable (k : ℕ)
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic exterior coordinates are exactly the existing complete ONB coordinates. -/
theorem exteriorCoordinates_eq (q : OrthonormalBasis (Fin n) ℂ H) :
    exteriorCoordinates q k = (exteriorTensorOrthonormalBasis q k).toBasis.equivFun := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exterior basis is the underlying basis of the full ONB. -/
theorem exteriorCoordinateBasis_eq (q : OrthonormalBasis (Fin n) ℂ H) :
    exteriorCoordinateBasis q k = (exteriorTensorOrthonormalBasis q k).toBasis := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic symmetric coordinates are exactly the existing complete ONB coordinates. -/
theorem symmetricCoordinates_eq (q : OrthonormalBasis (Fin n) ℂ H) :
    symmetricCoordinates q k = (symmetricTensorOrthonormalBasis q k).toBasis.equivFun := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric basis is the underlying basis of the full ONB. -/
theorem symmetricCoordinateBasis_eq (q : OrthonormalBasis (Fin n) ℂ H) :
    symmetricCoordinateBasis q k = (symmetricTensorOrthonormalBasis q k).toBasis := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic coordinates agree with the actual Hilbert coordinate isometry on every vector. -/
theorem exteriorCoordinates_eq_repr (q : OrthonormalBasis (Fin n) ℂ H) :
    exteriorCoordinates q k =
      (exteriorTensorOrthonormalBasis q k).repr.toLinearEquiv.trans
        (WithLp.linearEquiv 2 ℂ ({f : Fin k → Fin n // StrictMono f} → ℂ)) := by
  rw [exteriorCoordinates_eq]
  ext x I
  exact (exteriorTensorOrthonormalBasis q k).coe_toBasis_repr_apply x I

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic coordinates agree with the actual Hilbert coordinate isometry on every vector. -/
theorem symmetricCoordinates_eq_repr (q : OrthonormalBasis (Fin n) ℂ H) :
    symmetricCoordinates q k =
      (symmetricTensorOrthonormalBasis q k).repr.toLinearEquiv.trans
        (WithLp.linearEquiv 2 ℂ ({f : Fin k → Fin n // Monotone f} → ℂ)) := by
  rw [symmetricCoordinates_eq]
  ext x I
  exact (symmetricTensorOrthonormalBasis q k).coe_toBasis_repr_apply x I

end Correspondence

set_option backward.isDefEq.respectTransparency false in
/-- Each exterior coordinate basis vector is its prescribed normalized alternating tensor. -/
theorem exteriorCoordinateBasis_apply_eq_basisVector
    (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ)
    (I : {f : Fin k → Fin n // StrictMono f}) :
    exteriorCoordinateBasis q k I = exteriorBasisVector q k I := by
  apply Subtype.ext
  exact exteriorTensorOrthonormalBasis_apply q k I

/-- The actual exterior coordinates satisfy every prescribed unit-coordinate equation. -/
theorem exteriorCoordinates_apply_basisVector (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ)
    (I : {f : Fin k → Fin n // StrictMono f}) :
    exteriorCoordinates q k (exteriorBasisVector q k I) = Pi.single I 1 := by
  classical
  rw [← exteriorCoordinateBasis_apply_eq_basisVector, exteriorCoordinates]
  ext j
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Each symmetric coordinate basis vector has its prescribed multiplicity normalization. -/
theorem symmetricCoordinateBasis_apply_eq_basisVector
    (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ)
    (I : {f : Fin k → Fin n // Monotone f}) :
    symmetricCoordinateBasis q k I = symmetricBasisVector q k I := by
  apply Subtype.ext
  exact symmetricTensorOrthonormalBasis_apply q k I

/-- The actual symmetric coordinates satisfy every prescribed unit-coordinate equation. -/
theorem symmetricCoordinates_apply_basisVector (q : OrthonormalBasis (Fin n) ℂ H) (k : ℕ)
    (I : {f : Fin k → Fin n // Monotone f}) :
    symmetricCoordinates q k (symmetricBasisVector q k I) = Pi.single I 1 := by
  classical
  rw [← symmetricCoordinateBasis_apply_eq_basisVector, symmetricCoordinates]
  ext j
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

section Characterization
variable (k : ℕ)

/-- The full exterior coordinate equivalence exists uniquely from its prescribed unit coordinates. -/
theorem existsUnique_exteriorCoordinates (q : OrthonormalBasis (Fin n) ℂ H) :
    ∃! e : (Submodule.span ℂ (Set.range (normalizedAlternatingTensor (Fin k) H))) ≃ₗ[ℂ]
        ({f : Fin k → Fin n // StrictMono f} → ℂ),
      ∀ I, e (exteriorBasisVector q k I) = Pi.single I 1 := by
  refine ⟨exteriorCoordinates q k, exteriorCoordinates_apply_basisVector q k, ?_⟩
  intro e he
  apply LinearEquiv.toLinearMap_injective
  apply (exteriorCoordinateBasis q k).ext
  intro I
  rw [exteriorCoordinateBasis_apply_eq_basisVector]
  exact (he I).trans (exteriorCoordinates_apply_basisVector q k I).symm

/-- The full symmetric coordinate equivalence exists uniquely with both exact normalizations. -/
theorem existsUnique_symmetricCoordinates (q : OrthonormalBasis (Fin n) ℂ H) :
    ∃! e : (Submodule.span ℂ (Set.range (normalizedSymmetricTensor (Fin k) H))) ≃ₗ[ℂ]
        ({f : Fin k → Fin n // Monotone f} → ℂ),
      ∀ I, e (symmetricBasisVector q k I) = Pi.single I 1 := by
  refine ⟨symmetricCoordinates q k, symmetricCoordinates_apply_basisVector q k, ?_⟩
  intro e he
  apply LinearEquiv.toLinearMap_injective
  apply (symmetricCoordinateBasis q k).ext
  intro I
  rw [symmetricCoordinateBasis_apply_eq_basisVector]
  exact (he I).trans (symmetricCoordinates_apply_basisVector q k I).symm

end Characterization

end PiTensorProduct
