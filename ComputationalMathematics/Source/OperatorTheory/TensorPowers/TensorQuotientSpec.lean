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

/-! # Tensor Quotient specification -/

set_option autoImplicit false

noncomputable section

universe u v

namespace NumStability.OperatorTheory.Specifications

/-- Descent of a bilinear functional through the defining quotient relations. -/
def tensorQuotientFunctionalDescent : Prop :=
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
    (∀ E E' : F, project E = project E' → ∀ (u : H) (v : K),
      E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2)) =
        E'.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2))) ∧
    (∃ (Phi : Q →ₗ[ℂ] (H →ₛₗ[starRingEnd ℂ] (K →ₛₗ[starRingEnd ℂ] ℂ)))
        (Psi : Q →ₛₗ[starRingEnd ℂ] (H →ₗ[ℂ] K →ₗ[ℂ] ℂ)),
      (∀ (E : F) (u : H) (v : K),
        Phi (project E) u v =
          E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2))) ∧
      (∀ (c : ℂ) (x : H) (y : K) (u : H) (v : K),
        Phi (project (c • symbol x y)) u v =
          c * (inner ℂ u x * inner ℂ v y)) ∧
      (∀ (E : F) (u : H) (v : K),
        Psi (project E) u v =
          E.sum (fun p c => star c * (inner ℂ p.1 u * inner ℂ p.2 v))) ∧
      (∀ (t : Q) (u : H) (v : K), Psi t u v = star (Phi t u v)) ∧
      (∀ (a b : ℂ) (t : Q) (u₁ u₂ : H) (v : K),
        Phi t (a • u₁ + b • u₂) v =
          star a * Phi t u₁ v + star b * Phi t u₂ v) ∧
      (∀ (a b : ℂ) (t : Q) (u : H) (v₁ v₂ : K),
        Phi t u (a • v₁ + b • v₂) =
          star a * Phi t u v₁ + star b * Phi t u v₂) ∧
      (∀ (a b : ℂ) (t : Q) (u₁ u₂ : H) (v : K),
        Psi t (a • u₁ + b • u₂) v = a * Psi t u₁ v + b * Psi t u₂ v) ∧
      (∀ (a b : ℂ) (t : Q) (u : H) (v₁ v₂ : K),
        Psi t u (a • v₁ + b • v₂) = a * Psi t u v₁ + b * Psi t u v₂) ∧
      (∀ (c : ℂ) (t : Q) (u : H) (v : K),
        Psi (c • t) u v = star c * Psi t u v))

end NumStability.OperatorTheory.Specifications
