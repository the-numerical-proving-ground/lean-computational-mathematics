/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.SymmetryOperators
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.SymmetricProductSpec
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! # Symmetry Operators specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Signed and unsigned averages of permutation operators on the tensor power. -/
def symmetryOperatorsDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) (x : Fin k → H),
    PiTensorProduct.tensorAntisymmetrizer (Fin k) H (PiTensorProduct.tprod ℂ x) =
      wedgeCoefficient k • normalizedWedge k hk x ∧
    PiTensorProduct.tensorSymmetrizer (Fin k) H (PiTensorProduct.tprod ℂ x) =
      wedgeCoefficient k • normalizedSymmetricProduct k hk x

set_option backward.isDefEq.respectTransparency false in

/-- Well-defined projection operators on the alternating and symmetric spans. -/
def symmetryOperatorsWellDefined : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k),
    letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedAddCommGroup
    letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productSeminormedAddCommGroup
    letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productInnerProductSpace
    letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedSpace
    let PA := PiTensorProduct.tensorAntisymmetrizer (Fin k) H
    let PS := PiTensorProduct.tensorSymmetrizer (Fin k) H
    (∃! Q : PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
        PiTensorProduct ℂ (fun _ : Fin k => H),
      ∀ x : Fin k → H, Q (PiTensorProduct.tprod ℂ x) =
        wedgeCoefficient k • normalizedWedge k hk x) ∧
    (∃! Q : PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
        PiTensorProduct ℂ (fun _ : Fin k => H),
      ∀ x : Fin k → H, Q (PiTensorProduct.tprod ℂ x) =
        wedgeCoefficient k • normalizedSymmetricProduct k hk x) ∧
    (∀ t, PA (PA t) = PA t) ∧
    (∀ t, PS (PS t) = PS t) ∧
    (∀ z w, inner ℂ (PA z) w = inner ℂ z (PA w)) ∧
    (∀ z w, inner ℂ (PS z) w = inner ℂ z (PS w)) ∧
    LinearMap.range PA = Submodule.span ℂ (Set.range (normalizedWedge k hk (H := H))) ∧
    LinearMap.range PS = Submodule.span ℂ (Set.range (normalizedSymmetricProduct k hk (H := H))) ∧
    PA.IsSymmetricProjection ∧ PS.IsSymmetricProjection

end NumStability.OperatorTheory.Specifications
