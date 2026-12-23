/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fin.VecNotation

/-! # Tensor Forms specification -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

universe u v w

namespace NumStability.OperatorTheory.Specifications

/-- Equivalence of separate linearity and representation by a multilinear map. -/
def multilinearBundledCharacterization : Prop :=
  (∀ (k : ℕ) (V : Fin (k + 1) → Type u) (W : Type v)
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, FiniteDimensional ℂ (V i)]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (F : (∀ i, V i) → W),
    (∃ T : MultilinearMap (RingHom.id ℂ) V W, ∀ m, T m = F m) ↔
      ∀ (i : Fin (k + 1)) (m : ∀ j, V j) (a b : ℂ) (x y : V i),
        F (Function.update m i (a • x + b • y)) =
          a • F (Function.update m i x) + b • F (Function.update m i y)) ∧
  (∀ (k : ℕ) (V : Fin (k + 1) → Type u)
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, FiniteDimensional ℂ (V i)] (F : (∀ i, V i) → ℂ),
    (∃ T : MultilinearMap (RingHom.id ℂ) V ℂ, ∀ m, T m = F m) ↔
      ∀ (i : Fin (k + 1)) (m : ∀ j, V j) (a b : ℂ) (x y : V i),
        F (Function.update m i (a • x + b • y)) =
          a * F (Function.update m i x) + b * F (Function.update m i y)) ∧
  (∀ (V : Type u) (W : Type v) (Z : Type w)
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
      (F : V → W → Z),
    (∃ B : V →ₗ[ℂ] W →ₗ[ℂ] Z, ∀ x y, B x y = F x y) ↔
      (∀ (a b : ℂ) (u : V) (v₁ v₂ : W),
        F u (a • v₁ + b • v₂) = a • F u v₁ + b • F u v₂) ∧
      (∀ (a b : ℂ) (u₁ u₂ : V) (v : W),
        F (a • u₁ + b • u₂) v = a • F u₁ v + b • F u₂ v))

/-- Equivalence of slotwise scalar laws and bundled mixed-linear maps. -/
def mixedAndSesquilinearBundledCharacterization : Prop :=
  (∀ (k : ℕ) (V : Fin (k + 1) → Type u)
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, FiniteDimensional ℂ (V i)]
      (conjugateSlot : Fin (k + 1) → Bool) (F : (∀ i, V i) → ℂ),
    (∀ (i : Fin (k + 1)) (m : ∀ j, V j),
      ∃ L : V i →ₛₗ[if conjugateSlot i then starRingEnd ℂ else RingHom.id ℂ] ℂ,
        ∀ x : V i, L x = F (Function.update m i x)) ↔
    (∀ (i : Fin (k + 1)) (m : ∀ j, V j) (a b : ℂ) (x y : V i),
      F (Function.update m i (a • x + b • y)) =
        (if conjugateSlot i then star a else a) * F (Function.update m i x) +
        (if conjugateSlot i then star b else b) * F (Function.update m i y))) ∧
  (∀ (k : ℕ) (V : Fin (k + 1) → Type u)
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, FiniteDimensional ℂ (V i)] (F : (∀ i, V i) → ℂ),
    (∀ (i : Fin (k + 1)) (m : ∀ j, V j),
      ∃ L : V i →ₛₗ[starRingEnd ℂ] ℂ,
        ∀ x : V i, L x = F (Function.update m i x)) ↔
    (∀ (i : Fin (k + 1)) (m : ∀ j, V j) (a b : ℂ) (x y : V i),
      F (Function.update m i (a • x + b • y)) =
        star a * F (Function.update m i x) + star b * F (Function.update m i y))) ∧
  (∀ (K : Type u) (H : Type v)
      [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K]
      [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
      (F : K → H → ℂ),
    (∃ B : K →ₛₗ[starRingEnd ℂ] (H →ₗ[ℂ] ℂ), ∀ u v, B u v = F u v) ↔
      (∀ (a b : ℂ) (u₁ u₂ : K) (v : H),
        F (a • u₁ + b • u₂) v = star a * F u₁ v + star b * F u₂ v) ∧
      (∀ (a b : ℂ) (u : K) (v₁ v₂ : H),
        F u (a • v₁ + b • v₂) = a * F u v₁ + b * F u v₂)) ∧
  (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H],
    ∃ B : H →ₛₗ[starRingEnd ℂ] (H →ₗ[ℂ] ℂ),
      (∀ u : H, B u = (innerSL ℂ u).toLinearMap) ∧
      (∀ u v : H, B u v = inner ℂ u v))

/-- Unique expansion of a bilinear form in the first argument relative to an orthonormal basis. -/
def orthonormalBilinearVectorRepresentation : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (n : ℕ) (e : OrthonormalBasis (Fin n) ℂ H),
    (∀ B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ,
      ∃! x : Fin n → H, ∀ u v : H,
        star (B u v) = ∑ j, inner ℂ u (e j) * inner ℂ v (x j)) ∧
    (∀ x : Fin n → H,
      let B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
        ∑ j, LinearMap.BilinForm.linMulLin
          (innerSL ℂ (e j)).toLinearMap (innerSL ℂ (x j)).toLinearMap
      (∀ u v : H, B u v = ∑ j, inner ℂ (e j) u * inner ℂ (x j) v) ∧
      (∀ u v : H,
        star (B u v) = ∑ j, inner ℂ u (e j) * inner ℂ v (x j)))

end NumStability.OperatorTheory.Specifications
