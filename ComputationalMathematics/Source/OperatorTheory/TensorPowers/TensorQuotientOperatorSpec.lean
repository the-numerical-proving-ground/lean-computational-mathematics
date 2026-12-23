/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finsupp.Single
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Tensor Quotient Operator specification -/

set_option autoImplicit false
noncomputable section
universe u v

namespace NumStability.OperatorTheory.Specifications

/-- Existence and uniqueness of the map induced by two factor operators on the quotient. -/
def tensorQuotientOperator : Prop :=
  ∀ (H : Type u) (K : Type v)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K],
    let F := (H × K) →₀ ℂ
    let symbol : H → K → F := fun x y => Finsupp.single (x, y) 1
    let generators : Set F :=
      {r | (∃ (a : ℂ) (x : H) (y : K),
              r = a • symbol x y - symbol (a • x) y) ∨
           (∃ (a : ℂ) (x : H) (y : K),
              r = a • symbol x y - symbol x (a • y)) ∨
           (∃ (x₁ x₂ : H) (y : K),
              r = symbol x₁ y + symbol x₂ y - symbol (x₁ + x₂) y) ∨
           (∃ (x : H) (y₁ y₂ : K),
              r = symbol x y₁ + symbol x y₂ - symbol x (y₁ + y₂))}
    let R := Submodule.span ℂ generators
    let Q := F ⧸ R
    let project : F →ₗ[ℂ] Q := R.mkQ
    ∃ Phi : Q ≃ₗ[ℂ] H →ₛₗ[starRingEnd ℂ] K →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ (E : F) (u : H) (v : K), Phi.toLinearMap (project E) u v =
        E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2))) ∧
      ∀ (A : H →ₗ[ℂ] H) (B : K →ₗ[ℂ] K),
        ∃ T : Q →ₗ[ℂ] Q,
          (∀ (x : H) (y : K), T (project (symbol x y)) = project (symbol (A x) (B y))) ∧
          (∀ E : F, T (project E) =
            E.sum (fun p c => c • project (symbol (A p.1) (B p.2)))) ∧
          (∀ E E' : F, E - E' ∈ R →
            E.sum (fun p c => c • project (symbol (A p.1) (B p.2))) =
              E'.sum (fun p c => c • project (symbol (A p.1) (B p.2)))) ∧
          (∀ U : Q →ₗ[ℂ] Q,
            (∀ (x : H) (y : K), U (project (symbol x y)) = project (symbol (A x) (B y))) →
              U = T)

end NumStability.OperatorTheory.Specifications
