/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Multilinear.LinearCombination
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorFormsSpec

/-! # Mixed Sesquilinear Characterization -/

set_option autoImplicit false

universe u v

namespace NumStability.OperatorTheory

private theorem exists_semilinearFunctional_iff
    {V : Type u} [AddCommGroup V] [Module ℂ V] (σ : ℂ →+* ℂ) (f : V → ℂ) :
    (∃ L : V →ₛₗ[σ] ℂ, ∀ x, L x = f x) ↔
      ∀ (a b : ℂ) (x y : V),
        f (a • x + b • y) = σ a * f x + σ b * f y := by
  constructor
  · rintro ⟨L, hL⟩ a b x y
    simp only [← hL, map_add, map_smulₛₗ, smul_eq_mul]
  · intro h
    refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
    · intro x y
      simpa using h 1 1 x y
    · intro a x
      simpa [smul_eq_mul] using h a 0 x 0

theorem mixedAndSesquilinearBundledCharacterization :
    Specifications.mixedAndSesquilinearBundledCharacterization.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V _ _ _ conjugateSlot F
    have scalar (i : Fin (k + 1)) (a : ℂ) :
        (if conjugateSlot i then starRingEnd ℂ else RingHom.id ℂ) a =
          (if conjugateSlot i then star a else a) := by
      cases conjugateSlot i <;> simp
    simpa only [scalar] using forall_congr' fun i => forall_congr' fun m =>
      exists_semilinearFunctional_iff
        (if conjugateSlot i then starRingEnd ℂ else RingHom.id ℂ)
        (fun t => F (Function.update m i t))
  · intro k V _ _ _ F
    exact forall_congr' fun i => forall_congr' fun m =>
      exists_semilinearFunctional_iff (starRingEnd ℂ) fun t => F (Function.update m i t)
  · intro K H _ _ _ _ _ _ F
    simpa only [starRingEnd_apply, smul_eq_mul] using
      MultilinearForms.exists_semilinearLinearMap_iff (starRingEnd ℂ) F
  · intro H _ _ _
    exact ⟨innerₛₗ ℂ, fun _ => rfl, fun _ _ => rfl⟩

end NumStability.OperatorTheory
