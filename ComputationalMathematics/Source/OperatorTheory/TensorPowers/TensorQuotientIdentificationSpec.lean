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

/-! # Tensor Quotient Identification specification -/

set_option autoImplicit false
noncomputable section
universe u v

namespace NumStability.OperatorTheory.Specifications

/-- Functional realization of a tensor class and the action on elementary pairs. -/
def tensorQuotientFunctionalIdentification : Prop :=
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
    Function.Surjective project ∧
    LinearMap.ker project = R ∧
    (∀ r ∈ generators, project r = 0) ∧
    (∀ E E' : F, project E = project E' ↔ E - E' ∈ R) ∧
    (∃ b : H →ₗ[ℂ] K →ₗ[ℂ] Q,
      ∀ (x : H) (y : K), b x y = project (symbol x y)) ∧
    (∃ (Phi : Q ≃ₗ[ℂ] H →ₛₗ[starRingEnd ℂ] K →ₛₗ[starRingEnd ℂ] ℂ)
        (Psi : Q ≃ₛₗ[starRingEnd ℂ] H →ₗ[ℂ] K →ₗ[ℂ] ℂ),
      (∀ (E : F) (u : H) (v : K),
        Phi.toLinearMap (project E) u v =
          E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2))) ∧
      (∀ (E : F) (u : H) (v : K),
        Psi.toLinearMap (project E) u v =
          E.sum (fun p c => star c * (inner ℂ p.1 u * inner ℂ p.2 v))) ∧
      (∀ (t : Q) (u : H) (v : K),
        Psi.toLinearMap t u v = star (Phi.toLinearMap t u v)) ∧
      (∀ (c : ℂ) (x : H) (y : K) (u : H) (v : K),
        Phi.toLinearMap (project (c • symbol x y)) u v =
          c * (inner ℂ u x * inner ℂ v y)) ∧
      (∀ (c : ℂ) (x : H) (y : K) (u : H) (v : K),
        Psi.toLinearMap (project (c • symbol x y)) u v =
          star c * (inner ℂ x u * inner ℂ y v)))

end NumStability.OperatorTheory.Specifications
