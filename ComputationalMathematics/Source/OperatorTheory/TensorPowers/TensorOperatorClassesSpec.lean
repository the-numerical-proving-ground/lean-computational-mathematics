/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Tensor Operator Classes specification -/

set_option autoImplicit false
noncomputable section
universe u
open scoped TensorProduct

namespace NumStability.OperatorTheory.Specifications

set_option backward.isDefEq.respectTransparency false in

/-- Self-adjoint factors induce a self-adjoint product and the converse can fail. -/
def tensorHermitian : Prop :=
  (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A B : H →ₗ[ℂ] H),
    LinearMap.adjoint A = A → LinearMap.adjoint B = B →
      LinearMap.adjoint (TensorProduct.map A B) = TensorProduct.map A B) ∧
  (∃ (n : ℕ) (A B : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
    LinearMap.adjoint (TensorProduct.map A B) = TensorProduct.map A B ∧
      ¬ (LinearMap.adjoint A = A ∧ LinearMap.adjoint B = B))

set_option backward.isDefEq.respectTransparency false in

/-- Unitary factors induce a unitary product and the converse can fail. -/
def tensorUnitary : Prop :=
  (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A B : H →ₗ[ℂ] H),
    (A.comp (LinearMap.adjoint A) = LinearMap.id ∧
      (LinearMap.adjoint A).comp A = LinearMap.id) →
    (B.comp (LinearMap.adjoint B) = LinearMap.id ∧
      (LinearMap.adjoint B).comp B = LinearMap.id) →
    let T := TensorProduct.map A B
    T.comp (LinearMap.adjoint T) = LinearMap.id ∧
      (LinearMap.adjoint T).comp T = LinearMap.id) ∧
  (∃ (n : ℕ) (A B : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
    let T := TensorProduct.map A B
    (T.comp (LinearMap.adjoint T) = LinearMap.id ∧
      (LinearMap.adjoint T).comp T = LinearMap.id) ∧
    ¬ ((A.comp (LinearMap.adjoint A) = LinearMap.id ∧
        (LinearMap.adjoint A).comp A = LinearMap.id) ∧
      (B.comp (LinearMap.adjoint B) = LinearMap.id ∧
        (LinearMap.adjoint B).comp B = LinearMap.id)))

set_option backward.isDefEq.respectTransparency false in

/-- Normal factors induce a normal product, with a converse when both factors are nonzero. -/
def tensorNormal : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A B : H →ₗ[ℂ] H),
    let T := TensorProduct.map A B
    ((A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A) →
      (B.comp (LinearMap.adjoint B) = (LinearMap.adjoint B).comp B) →
      T.comp (LinearMap.adjoint T) = (LinearMap.adjoint T).comp T) ∧
    (A ≠ 0 → B ≠ 0 →
      (T.comp (LinearMap.adjoint T) = (LinearMap.adjoint T).comp T ↔
        (A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A) ∧
        (B.comp (LinearMap.adjoint B) = (LinearMap.adjoint B).comp B)))

end NumStability.OperatorTheory.Specifications
