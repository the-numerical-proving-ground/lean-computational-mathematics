/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.SubmatrixSpec
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorBasis
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import Mathlib.LinearAlgebra.Determinant

/-! # Symmetry Power Matrix specification -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators
namespace NumStability.OperatorTheory.Specifications

set_option backward.isDefEq.respectTransparency false in

/-- Matrix of an exterior power in the wedge basis expressed by minors. -/
def exteriorCompoundMinors : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n k : ℕ) (hk : 0 < k) (q : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H)
    (I J : {f : Fin k → Fin n // StrictMono f}),
    letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedAddCommGroup
    letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productSeminormedAddCommGroup
    letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productInnerProductSpace
    letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedSpace
    LinearMap.toMatrix (PiTensorProduct.exteriorTensorOrthonormalBasis q k).toBasis
      (PiTensorProduct.exteriorTensorOrthonormalBasis q k).toBasis
      (PiTensorProduct.exteriorTensorMap A) I J =
      Matrix.det (increasingSubmatrix hk (LinearMap.toMatrix q.toBasis q.toBasis A) I J)

/-- Action in the top exterior degree given by the determinant. -/
def topExteriorDeterminant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n : ℕ) (_hn : 0 < n) (_q : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H),
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin n) H))) = 1 ∧
    PiTensorProduct.exteriorTensorMap (ι := Fin n) A = LinearMap.det A • LinearMap.id

set_option backward.isDefEq.respectTransparency false in

/-- Entries of a symmetric power computed from permanents with multiplicity normalization. -/
def symmetricPowerPermanentEntries : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n k : ℕ) (_hk : 0 < k) (q : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H)
    (I J : {f : Fin k → Fin n // Monotone f}),
    letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedAddCommGroup
    letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productSeminormedAddCommGroup
    letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productInnerProductSpace
    letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedSpace
    let M := LinearMap.toMatrix q.toBasis q.toBasis A
    let R : Matrix (Fin k) (Fin k) ℂ := M.submatrix I.val J.val
    let mI : ℕ := ∏ a : Fin n, Nat.factorial (Fintype.card {i // I.val i = a})
    let mJ : ℕ := ∏ a : Fin n, Nat.factorial (Fintype.card {i // J.val i = a})
    (∀ r s, R r s = M (I.val r) (J.val s)) ∧
    LinearMap.toMatrix (PiTensorProduct.symmetricTensorOrthonormalBasis q k).toBasis
      (PiTensorProduct.symmetricTensorOrthonormalBasis q k).toBasis
      (PiTensorProduct.symmetricTensorMap A) I J =
      ((Real.sqrt ((mI * mJ : ℕ) : ℝ))⁻¹ : ℂ) * Matrix.permanent R

set_option backward.isDefEq.respectTransparency false in

/-- Permanent of a matrix recovered from an entry of its symmetric power. -/
def topSymmetricPermanentEntry : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n : ℕ) (_hn : 0 < n) (q : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H),
    letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin n => H)) :=
      PiTensorProduct.productNormedAddCommGroup
    letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin n => H)) :=
      PiTensorProduct.productSeminormedAddCommGroup
    letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin n => H)) :=
      PiTensorProduct.productInnerProductSpace
    letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin n => H)) :=
      PiTensorProduct.productNormedSpace
    LinearMap.toMatrix (PiTensorProduct.symmetricTensorOrthonormalBasis q n).toBasis
      (PiTensorProduct.symmetricTensorOrthonormalBasis q n).toBasis
      (PiTensorProduct.symmetricTensorMap A) ⟨id,monotone_id⟩ ⟨id,monotone_id⟩ =
      Matrix.permanent (LinearMap.toMatrix q.toBasis q.toBasis A)

end NumStability.OperatorTheory.Specifications
