/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Conjugate Dual specification -/

set_option autoImplicit false
noncomputable section
universe u v
open scoped TensorProduct BigOperators
namespace NumStability.OperatorTheory.Specifications

/-- Space of conjugate-linear functionals on a complex vector space. -/
abbrev ConjugateDualSpace (K : Type v) [AddCommGroup K] [Module ℂ K] :=
  K →ₛₗ[starRingEnd ℂ] ℂ

/-- Relations enforcing linearity in the two slots of a formal tensor. -/
def tensorRelations (U : Type u) (V : Type v)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] : Prop :=
  (∀ (a : ℂ) (x : U) (y : V),
    a • TensorProduct.tmul ℂ x y = TensorProduct.tmul ℂ (a • x) y) ∧
  (∀ (a : ℂ) (x : U) (y : V),
    a • TensorProduct.tmul ℂ x y = TensorProduct.tmul ℂ x (a • y)) ∧
  (∀ (x₁ x₂ : U) (y : V),
    TensorProduct.tmul ℂ x₁ y + TensorProduct.tmul ℂ x₂ y =
      TensorProduct.tmul ℂ (x₁ + x₂) y) ∧
  (∀ (x : U) (y₁ y₂ : V),
    TensorProduct.tmul ℂ x y₁ + TensorProduct.tmul ℂ x y₂ =
      TensorProduct.tmul ℂ x (y₁ + y₂))

/-- Tensor representation of conjugate-linear functionals and its scalar conventions. -/
def conjugateDualRealization : Prop :=
  ∀ (H : Type u) (K : Type v)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K],
    (∀ g : K → ℂ,
      (∃ phi : ConjugateDualSpace K, ∀ x : K, phi x = g x) ↔
        ∀ (a b : ℂ) (x y : K),
          g (a • x + b • y) = star a * g x + star b * g y) ∧
    (∀ (phi psi : ConjugateDualSpace K) (a : ℂ) (x : K),
      (phi + psi) x = phi x + psi x ∧ (a • phi) x = a * phi x) ∧
    tensorRelations H K ∧
    tensorRelations (ConjugateDualSpace K) H

end NumStability.OperatorTheory.Specifications
