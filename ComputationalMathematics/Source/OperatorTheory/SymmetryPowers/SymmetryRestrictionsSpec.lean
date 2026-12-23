/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct

/-! # Symmetry Restrictions specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Restriction of the tensor power map to the span of wedges. -/
def exteriorOperatorDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    let S := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H))
    let T := PiTensorProduct.map (fun _ : Fin k => A)
    let R := PiTensorProduct.exteriorTensorMap (ι := Fin k) A
    (∀ x : Fin k → H,
      PiTensorProduct.normalizedAlternatingTensor (Fin k) H (fun i => A (x i)) ∈ S ∧
      T (PiTensorProduct.normalizedAlternatingTensor (Fin k) H x) =
        PiTensorProduct.normalizedAlternatingTensor (Fin k) H (fun i => A (x i))) ∧
    S.map T ≤ S ∧
    S.subtype.comp R = T.comp S.subtype ∧
    (∀ x : Fin k → H, R (PiTensorProduct.normalizedExteriorVector x) =
      PiTensorProduct.normalizedExteriorVector (fun i => A (x i))) ∧
    (∃! Q : S →ₗ[ℂ] S, ∀ x : Fin k → H,
      Q (PiTensorProduct.normalizedExteriorVector x) =
        PiTensorProduct.normalizedExteriorVector (fun i => A (x i)))

/-- Restriction of the tensor power map to the span of symmetric products. -/
def symmetricOperatorDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    let S := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H))
    let T := PiTensorProduct.map (fun _ : Fin k => A)
    let R := PiTensorProduct.symmetricTensorMap (ι := Fin k) A
    (∀ x : Fin k → H,
      PiTensorProduct.normalizedSymmetricTensor (Fin k) H (fun i => A (x i)) ∈ S ∧
      T (PiTensorProduct.normalizedSymmetricTensor (Fin k) H x) =
        PiTensorProduct.normalizedSymmetricTensor (Fin k) H (fun i => A (x i))) ∧
    S.map T ≤ S ∧
    S.subtype.comp R = T.comp S.subtype ∧
    (∀ x : Fin k → H, R (PiTensorProduct.normalizedSymmetricVector x) =
      PiTensorProduct.normalizedSymmetricVector (fun i => A (x i))) ∧
    (∃! Q : S →ₗ[ℂ] S, ∀ x : Fin k → H,
      Q (PiTensorProduct.normalizedSymmetricVector x) =
        PiTensorProduct.normalizedSymmetricVector (fun i => A (x i)))

end NumStability.OperatorTheory.Specifications
