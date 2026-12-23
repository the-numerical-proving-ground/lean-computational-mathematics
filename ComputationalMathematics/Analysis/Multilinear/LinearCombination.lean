/-
SPDX-License-Identifier: MIT
-/
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Bundling maps that preserve linear combinations

Reusable characterizations of multilinear and semilinear maps by preservation
of two-term linear combinations. No dimension, nontriviality, or finite-arity
assumptions are needed. The two-slot characterization bundles a map semilinear
in its first variable and linear in its second variable.
-/

set_option autoImplicit false

universe u v w t

namespace NumStability.MultilinearForms

/-- Separate preservation of two-term linear combinations bundles a multilinear map. -/
theorem exists_multilinearMap_iff
    {R : Type u} [Semiring R] {ι : Type v} [DecidableEq ι]
    {M : ι → Type w} {N : Type t}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [AddCommMonoid N] [Module R N] (f : (∀ i, M i) → N) :
    (∃ T : MultilinearMap (RingHom.id R) M N, ∀ m, T m = f m) ↔
      ∀ i m (a b : R) (x y : M i),
        f (Function.update m i (a • x + b • y)) =
          a • f (Function.update m i x) + b • f (Function.update m i y) := by
  classical
  constructor
  · rintro ⟨T, hT⟩ i m a b x y
    simp only [← hT, T.map_update_add, T.map_update_smul, RingHom.id_apply]
  · intro h
    refine ⟨MultilinearMap.mk' f ?_ ?_, fun _ => rfl⟩
    · intro m i x y
      simpa using h i m 1 1 x y
    · intro m i a x
      simpa using h i m a 0 x 0

/-- Two separate combination laws bundle a semilinear-linear two-slot map. -/
theorem exists_semilinearLinearMap_iff
    {R : Type u} [CommSemiring R] {M : Type v} {N : Type w} {P : Type t}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (σ : R →+* R) (f : M → N → P) :
    (∃ B : M →ₛₗ[σ] (N →ₗ[R] P), ∀ x y, B x y = f x y) ↔
      (∀ (a b : R) (x y : M) (z : N),
        f (a • x + b • y) z = σ a • f x z + σ b • f y z) ∧
      (∀ (a b : R) (x : M) (y z : N),
        f x (a • y + b • z) = a • f x y + b • f x z) := by
  constructor
  · rintro ⟨B, hB⟩
    constructor
    · intro a b x y z
      simp only [← hB, map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply]
    · intro a b x y z
      simp only [← hB, map_add, map_smul]
  · rintro ⟨h₁, h₂⟩
    let L : M → N →ₗ[R] P := fun x =>
      { toFun := f x
        map_add' := fun y z => by simpa using h₂ 1 1 x y z
        map_smul' := fun a y => by simpa using h₂ a 0 x y 0 }
    refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_ }, fun _ _ => rfl⟩
    · intro x y
      ext z
      simpa [L] using h₁ 1 1 x y z
    · intro a x
      ext z
      simpa [L] using h₁ a 0 x 0 z

end NumStability.MultilinearForms
