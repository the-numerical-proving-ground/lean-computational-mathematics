/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Additive Operator specification -/

set_option autoImplicit false
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

/-- Apply the given endomorphism in one slot and the identity in all remaining slots. -/
def singleSlotTensorOperator {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [_finiteH : FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H) (j : Fin k) :
    PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
      PiTensorProduct ℂ (fun _ : Fin k => H) :=
  PiTensorProduct.map
    (fun i : Fin k => if i = j then A else (LinearMap.id : H →ₗ[ℂ] H))

/-- Sum of the operators acting on one tensor position at a time. -/
def additiveTensorOperator {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) (A : H →ₗ[ℂ] H) :
    PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
      PiTensorProduct ℂ (fun _ : Fin k => H) :=
  ∑ j : Fin k, singleSlotTensorOperator k hk A j

/-- Expansion of the additive action as a sum over tensor positions. -/
def additiveOperatorDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (hk : 0 < k) (A : H →ₗ[ℂ] H),
    additiveTensorOperator k hk A =
      ∑ j : Fin k,
        (PiTensorProduct.map
          (fun i : Fin k => if i = j then A else (LinearMap.id : H →ₗ[ℂ] H)) :
          PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
            PiTensorProduct ℂ (fun _ : Fin k => H)) ∧
    (∀ (j : Fin k) (x : Fin k → H),
      singleSlotTensorOperator k hk A j (PiTensorProduct.tprod ℂ x) =
        PiTensorProduct.tprod ℂ
          (fun i : Fin k => if i = j then A (x i) else x i)) ∧
    (∀ x : Fin k → H,
      additiveTensorOperator k hk A (PiTensorProduct.tprod ℂ x) =
        ∑ j : Fin k,
          PiTensorProduct.tprod ℂ
            (fun i : Fin k => if i = j then A (x i) else x i))

end NumStability.OperatorTheory.Specifications
