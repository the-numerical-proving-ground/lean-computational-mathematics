/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! # Tensor Quotient Hilbert specification -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Dimension of the tensor quotient in terms of the two factor dimensions. -/
def tensorQuotientDimension : Prop :=
  ∀ (H : Type u)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H],
    let F := (H × H) →₀ ℂ
    let symbol : H → H → F := fun x y => Finsupp.single (x, y) 1
    let generators : Set F :=
      {r | (∃ (a : ℂ) (x : H) (y : H),
              r = a • symbol x y - symbol (a • x) y) ∨
           (∃ (a : ℂ) (x : H) (y : H),
              r = a • symbol x y - symbol x (a • y)) ∨
           (∃ (x₁ x₂ : H) (y : H),
              r = symbol x₁ y + symbol x₂ y - symbol (x₁ + x₂) y) ∨
           (∃ (x : H) (y₁ y₂ : H),
              r = symbol x y₁ + symbol x y₂ - symbol x (y₁ + y₂))}
    let R := Submodule.span ℂ generators
    let Q := F ⧸ R
    let project : F →ₗ[ℂ] Q := R.mkQ
    (∃ Phi : Q ≃ₗ[ℂ] H →ₛₗ[starRingEnd ℂ] H →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ (E : F) (u v : H), Phi.toLinearMap (project E) u v =
        E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2))) ∧
      FiniteDimensional ℂ Q ∧
      Module.finrank ℂ Q = (Module.finrank ℂ H) ^ 2 ∧
      Module.finrank ℂ (H →ₛₗ[starRingEnd ℂ] H →ₛₗ[starRingEnd ℂ] ℂ) =
        (Module.finrank ℂ H) ^ 2)

/-- Inner product on the quotient determined by the pairings of elementary tensors. -/
def tensorQuotientInnerProduct : Prop :=
  ∀ (H : Type u)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H],
    let F := (H × H) →₀ ℂ
    let symbol : H → H → F := fun x y => Finsupp.single (x, y) 1
    let generators : Set F :=
      {r | (∃ (a : ℂ) (x : H) (y : H),
              r = a • symbol x y - symbol (a • x) y) ∨
           (∃ (a : ℂ) (x : H) (y : H),
              r = a • symbol x y - symbol x (a • y)) ∨
           (∃ (x₁ x₂ : H) (y : H),
              r = symbol x₁ y + symbol x₂ y - symbol (x₁ + x₂) y) ∨
           (∃ (x : H) (y₁ y₂ : H),
              r = symbol x y₁ + symbol x y₂ - symbol x (y₁ + y₂))}
    let R := Submodule.span ℂ generators
    let Q := F ⧸ R
    let project : F →ₗ[ℂ] Q := R.mkQ
    (∃ Phi : Q ≃ₗ[ℂ] H →ₛₗ[starRingEnd ℂ] H →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ (E : F) (u v : H), Phi.toLinearMap (project E) u v =
        E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2))) ∧
      ∃ core : InnerProductSpace.Core ℂ Q,
      (∀ (x z y w : H),
        core.inner (project (symbol x y)) (project (symbol z w)) =
          inner ℂ x z * inner ℂ y w) ∧
      (∀ E D : F, core.inner (project E) (project D) =
        E.sum (fun p c => D.sum (fun q d =>
          star c * d * inner ℂ p.1 q.1 * inner ℂ p.2 q.2))) ∧
      (∀ t : Q, (core.inner t t).im = 0 ∧ 0 ≤ (core.inner t t).re ∧
        (core.inner t t = 0 ↔ t = 0)) ∧
      (∀ E E' D D' : F, E - E' ∈ R → D - D' ∈ R →
        E.sum (fun p c => D.sum (fun q d =>
          star c * d * inner ℂ p.1 q.1 * inner ℂ p.2 q.2)) =
        E'.sum (fun p c => D'.sum (fun q d =>
          star c * d * inner ℂ p.1 q.1 * inner ℂ p.2 q.2))) ∧
      (∀ B : Q →ₛₗ[starRingEnd ℂ] Q →ₗ[ℂ] ℂ,
        (∀ (x z y w : H), B (project (symbol x y)) (project (symbol z w)) =
          inner ℂ x z * inner ℂ y w) →
        ∀ s t : Q, B s t = core.inner s t))

/-- Orthonormal product basis of the two-factor tensor quotient. -/
def tensorQuotientBasis : Prop :=
  ∀ (H : Type u)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H],
    let F := (H × H) →₀ ℂ
    let symbol : H → H → F := fun x y => Finsupp.single (x, y) 1
    let generators : Set F :=
      {r | (∃ (a : ℂ) (x : H) (y : H),
              r = a • symbol x y - symbol (a • x) y) ∨
           (∃ (a : ℂ) (x : H) (y : H),
              r = a • symbol x y - symbol x (a • y)) ∨
           (∃ (x₁ x₂ : H) (y : H),
              r = symbol x₁ y + symbol x₂ y - symbol (x₁ + x₂) y) ∨
           (∃ (x : H) (y₁ y₂ : H),
              r = symbol x y₁ + symbol x y₂ - symbol x (y₁ + y₂))}
    let R := Submodule.span ℂ generators
    let Q := F ⧸ R
    let project : F →ₗ[ℂ] Q := R.mkQ
    (∃ Phi : Q ≃ₗ[ℂ] H →ₛₗ[starRingEnd ℂ] H →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ (E : F) (u v : H), Phi.toLinearMap (project E) u v =
        E.sum (fun p c => c * (inner ℂ u p.1 * inner ℂ v p.2))) ∧
      ∃ core : InnerProductSpace.Core ℂ Q,
      (∀ (x z y w : H),
        core.inner (project (symbol x y)) (project (symbol z w)) =
          inner ℂ x z * inner ℂ y w) ∧
      (∀ E D : F, core.inner (project E) (project D) =
        E.sum (fun p c => D.sum (fun q d =>
          star c * d * inner ℂ p.1 q.1 * inner ℂ p.2 q.2))) ∧
      (∀ B : Q →ₛₗ[starRingEnd ℂ] Q →ₗ[ℂ] ℂ,
        (∀ (x z y w : H), B (project (symbol x y)) (project (symbol z w)) =
          inner ℂ x z * inner ℂ y w) →
        ∀ s t : Q, B s t = core.inner s t) ∧
      (letI : NormedAddCommGroup Q := core.toNormedAddCommGroup
       letI : InnerProductSpace ℂ Q := InnerProductSpace.ofCore core.toCore
       ∀ (e f : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H),
         ∃ b : OrthonormalBasis
             (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H)) ℂ Q,
           ∀ i j, b (i, j) = project (symbol (e i) (f j))))

end NumStability.OperatorTheory.Specifications
