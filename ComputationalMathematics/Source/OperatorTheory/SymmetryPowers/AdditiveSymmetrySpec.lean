/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.AdditiveOperatorSpec
import ComputationalMathematics.Analysis.TensorProduct.AdditiveRestrictions

/-! # Additive Symmetry specification -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators
namespace NumStability.OperatorTheory.Specifications

/-- Invariance of the alternating and symmetric spans under the additive action. -/
def additiveInvariance : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) (A : H →ₗ[ℂ] H),
    (∀ t : PiTensorProduct ℂ (fun _ : Fin k => H),
      t ∈ Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H)) →
      additiveTensorOperator k hk A t ∈
        Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H))) ∧
    (∀ t : PiTensorProduct ℂ (fun _ : Fin k => H),
      t ∈ Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H)) →
      additiveTensorOperator k hk A t ∈
        Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H)))

/-- Formula for the additive action on a wedge of vectors. -/
def additiveWedge : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) (A : H →ₗ[ℂ] H),
    (∀ v : Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H)),
      (PiTensorProduct.additiveExteriorMap A v : PiTensorProduct ℂ (fun _ : Fin k => H)) =
        additiveTensorOperator k hk A v) ∧
    ∀ (α : Fin k → ℂ) (x : Fin k → H), LinearIndependent ℂ x →
      (∀ i, A (x i) = α i • x i) →
      PiTensorProduct.normalizedExteriorVector x ≠ 0 ∧
        PiTensorProduct.additiveExteriorMap A (PiTensorProduct.normalizedExteriorVector x) =
          (∑ i,α i) • PiTensorProduct.normalizedExteriorVector x

end NumStability.OperatorTheory.Specifications
