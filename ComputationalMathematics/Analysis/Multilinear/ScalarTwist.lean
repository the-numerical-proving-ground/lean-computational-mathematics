/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.Module.RingHom
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor products for mixed complex variance

Each slot retains its additive group. In a conjugate-linear slot, the new
scalar action multiplies by the conjugated scalar in the original space.
The corresponding ordinary tensor product represents functions with the
prescribed slotwise scalar laws.
-/

set_option autoImplicit false

namespace NumStability.MultilinearForms

/-- The scalar homomorphism prescribed by the variance of a slot. -/
def mixedSlotScalar : Bool → ℂ →+* ℂ
  | false => RingHom.id ℂ
  | true => starRingEnd ℂ

@[simp]
theorem mixedSlotScalar_apply_apply (conjugate : Bool) (a : ℂ) :
    mixedSlotScalar conjugate (mixedSlotScalar conjugate a) = a := by
  cases conjugate <;> simp [mixedSlotScalar]

/-- The original additive carrier with its scalar action pulled back by `mixedSlotScalar`. -/
def ScalarTwist (_conjugate : Bool) (V : Type*) := V

instance (conjugate : Bool) (V : Type*) [AddCommGroup V] :
    AddCommGroup (ScalarTwist conjugate V) :=
  inferInstanceAs (AddCommGroup V)

instance (conjugate : Bool) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℂ (ScalarTwist conjugate V) :=
  Module.compHom V (mixedSlotScalar conjugate)

/-- Scalar multiplication in the twisted slot, expressed in the original space. -/
theorem scalarTwist_smul (conjugate : Bool) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : ℂ) (x : ScalarTwist conjugate V) :
    (show V from a • x) = mixedSlotScalar conjugate a • (show V from x) :=
  rfl

open Function

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The original slotwise laws, with `true` marking a conjugate-linear slot. -/
def IsMixedSemilinear (conjugate : ι → Bool) (f : (∀ i, V i) → ℂ) : Prop :=
  (∀ (m : ∀ i, V i) (i : ι) (x y : V i),
    f (update m i (x + y)) = f (update m i x) + f (update m i y)) ∧
  (∀ (m : ∀ i, V i) (i : ι) (a : ℂ) (x : V i),
    f (update m i (a • x)) = mixedSlotScalar (conjugate i) a • f (update m i x))

/-- The same function is multilinear after twisting each prescribed slot. -/
theorem isMixedSemilinear_iff_exists_multilinearMap (conjugate : ι → Bool)
    (f : (∀ i, V i) → ℂ) :
    IsMixedSemilinear conjugate f ↔
      ∃ g : MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist (conjugate i) (V i)) ℂ,
        ∀ m : ∀ i, V i, g m = f m := by
  constructor
  · rintro ⟨hadd, hsmul⟩
    refine ⟨MultilinearMap.mk' (fun m => f m) ?_ ?_, fun _ => rfl⟩
    · intro m i x y
      exact hadd m i x y
    · intro m i a x
      simpa only [mixedSlotScalar_apply_apply] using! hsmul m i (mixedSlotScalar (conjugate i) a) x
  · rintro ⟨g, hg⟩
    refine ⟨?_, ?_⟩
    · intro m i x y
      simpa only [hg] using! g.map_update_add m i x y
    · intro m i a x
      have h := g.map_update_smul m i (mixedSlotScalar (conjugate i) a) x
      change g (update m i (mixedSlotScalar (conjugate i) (mixedSlotScalar (conjugate i) a) • x)) =
        mixedSlotScalar (conjugate i) a • g (update m i x) at h
      simpa only [mixedSlotScalar_apply_apply, hg] using! h

/-- The ordinary tensor of the twisted spaces represents `f` on pure tensors. -/
theorem existsUnique_linearMap_mixedTensor (conjugate : ι → Bool) (f : (∀ i, V i) → ℂ)
    (hf : IsMixedSemilinear conjugate f) :
    ∃! L : PiTensorProduct ℂ (fun i => ScalarTwist (conjugate i) (V i)) →ₗ[ℂ] ℂ,
      ∀ m : ∀ i, V i,
        L (PiTensorProduct.tprod ℂ (s := fun i => ScalarTwist (conjugate i) (V i)) m) = f m := by
  obtain ⟨g, hg⟩ := (isMixedSemilinear_iff_exists_multilinearMap conjugate f).mp hf
  refine ⟨PiTensorProduct.lift g, ?_, ?_⟩
  · intro m
    exact (PiTensorProduct.lift.tprod (φ := g) m).trans (hg m)
  · intro L hL
    exact PiTensorProduct.lift.unique (φ := g) fun m => (hL m).trans (hg m).symm

end NumStability.MultilinearForms
