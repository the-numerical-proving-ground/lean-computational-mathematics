/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.DependentPresentation
import ComputationalMathematics.Analysis.Multilinear.ScalarTwist
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Multifactor inner-product functionals with prescribed scalar variance

The two uses of a slot have complementary scalar actions. The evaluation
slot is twisted when it is conjugate-linear, and the representing slot is
twisted when evaluation is linear.

The functional on the dependent tensor product also acts on the finite-sum
quotient via its canonical equivalence. Its value on a class is the sum of
the prescribed slot pairings over any representative.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace

namespace NumStability.MultilinearForms

private def mixedSlotInnerPair (conjugate : Bool) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ScalarTwist (!conjugate) H →ₗ[ℂ] ScalarTwist conjugate H →ₗ[ℂ] ℂ := by
  cases conjugate
  · refine
      { toFun := fun x =>
          { toFun := fun u => inner ℂ (show H from x) (show H from u)
            map_add' := fun u v => inner_add_right _ _ _
            map_smul' := ?_ }
        map_add' := ?_
        map_smul' := ?_ }
    · intro a u
      exact inner_smul_right _ _ _
    · intro x y
      ext u
      exact inner_add_left _ _ _
    · intro a x
      ext u
      change inner ℂ (star a • (show H from x)) (show H from u) =
        a * inner ℂ (show H from x) (show H from u)
      simp [inner_smul_left]
  · refine
      { toFun := fun x =>
          { toFun := fun u => inner ℂ (show H from u) (show H from x)
            map_add' := fun u v => inner_add_left _ _ _
            map_smul' := ?_ }
        map_add' := ?_
        map_smul' := ?_ }
    · intro a u
      change inner ℂ (star a • (show H from u)) (show H from x) =
        a * inner ℂ (show H from u) (show H from x)
      simp [inner_smul_left]
    · intro x y
      ext u
      exact inner_add_right _ _ _
    · intro a x
      ext u
      exact inner_smul_right _ _ _

private theorem mixedSlotInnerPair_apply (conjugate : Bool) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x u : H) :
    mixedSlotInnerPair conjugate x u =
      if conjugate then inner ℂ u x else inner ℂ x u := by
  cases conjugate <;> rfl

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- The product of slot pairings descends linearly to the canonical multifactor tensor. -/
def mixedInnerTensorFunctional (conjugate : ι → Bool) :
    PiTensorProduct ℂ (fun i => ScalarTwist (!(conjugate i)) (H i)) →ₗ[ℂ]
      MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist (conjugate i) (H i)) ℂ :=
  PiTensorProduct.lift <|
    ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).piLinearMap).compLinearMap
      (fun i => mixedSlotInnerPair (conjugate i))

/-- Every elementary tensor acts by the product of the chosen slot pairings. -/
theorem mixedInnerTensorFunctional_tprod (conjugate : ι → Bool)
    (x u : ∀ i, H i) :
    mixedInnerTensorFunctional conjugate
      (PiTensorProduct.tprod ℂ (s := fun i => ScalarTwist (!(conjugate i)) (H i)) x) u =
      ∏ i, if conjugate i then inner ℂ (u i) (x i) else inner ℂ (x i) (u i) := by
  rw [mixedInnerTensorFunctional, PiTensorProduct.lift.tprod]
  change (∏ i, mixedSlotInnerPair (conjugate i) (x i) (u i)) = _
  simp only [mixedSlotInnerPair_apply]

/-- Every tensor class acts additively in each original evaluation slot and with its selected scalar law. -/
theorem mixedInnerTensorFunctional_isMixedSemilinear [DecidableEq ι] (conjugate : ι → Bool)
    (t : PiTensorProduct ℂ (fun i => ScalarTwist (!(conjugate i)) (H i))) :
    IsMixedSemilinear conjugate (fun u : ∀ i, H i => mixedInnerTensorFunctional conjugate t u) :=
  (isMixedSemilinear_iff_exists_multilinearMap conjugate _).2
    ⟨mixedInnerTensorFunctional conjugate t, fun _ => rfl⟩

/-- The same finite-sum rule holds for every family of coefficients and elementary vectors. -/
theorem mixedInnerTensorFunctional_sum {α : Type*} (conjugate : ι → Bool)
    (s : Finset α) (c : α → ℂ) (x : α → ∀ i, H i) (u : ∀ i, H i) :
    mixedInnerTensorFunctional conjugate
      (∑ a ∈ s, c a • PiTensorProduct.tprod ℂ
        (s := fun i => ScalarTwist (!(conjugate i)) (H i)) (x a)) u =
      ∑ a ∈ s, c a * ∏ i, if conjugate i then inner ℂ (u i) (x a i) else inner ℂ (x a i) (u i) := by
  simp [map_sum, sum_apply, mixedInnerTensorFunctional_tprod, smul_eq_mul]

/-- The prescribed elementary formula determines the whole tensor-to-functional map. -/
theorem mixedInnerTensorFunctional_unique (conjugate : ι → Bool)
    (L : PiTensorProduct ℂ (fun i => ScalarTwist (!(conjugate i)) (H i)) →ₗ[ℂ]
      MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist (conjugate i) (H i)) ℂ)
    (hL : ∀ x u : ∀ i, H i, L
      (PiTensorProduct.tprod ℂ (s := fun i => ScalarTwist (!(conjugate i)) (H i)) x) u =
      ∏ i, if conjugate i then inner ℂ (u i) (x i) else inner ℂ (x i) (u i)) :
    L = mixedInnerTensorFunctional conjugate := by
  apply PiTensorProduct.ext
  ext x u
  exact (hL x u).trans (mixedInnerTensorFunctional_tprod (H := H) conjugate x u).symm

private def untwistedSlot {V : Type*} [AddCommGroup V] [Module ℂ V] :
    V →ₗ[ℂ] ScalarTwist false V where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The all-conjugate realization acts on the ordinary tensor of the original spaces. -/
def conjugateInnerTensorFunctional : PiTensorProduct ℂ H →ₗ[ℂ]
    MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (H i)) ℂ :=
  (mixedInnerTensorFunctional (H := H) (fun _ => true)).comp
    (PiTensorProduct.map (fun _ => untwistedSlot))

theorem conjugateInnerTensorFunctional_tprod (x u : ∀ i, H i) :
    conjugateInnerTensorFunctional (PiTensorProduct.tprod ℂ x) u =
      ∏ i, inner ℂ (u i) (x i) := by
  simpa [conjugateInnerTensorFunctional, untwistedSlot] using
    (mixedInnerTensorFunctional_tprod (H := H) (fun _ => true) x u)

section LiteralQuotient

variable [DecidableEq ι]

/-- The mixed inner-product functional on actual classes of the finite-sum quotient. -/
def mixedTensorQuotientFunctional (conjugate : ι → Bool) :
    PiTensorPresentation.Space ℂ (fun i => ScalarTwist (!(conjugate i)) (H i)) →ₗ[ℂ]
      MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist (conjugate i) (H i)) ℂ :=
  (mixedInnerTensorFunctional (H := H) conjugate).comp
    (PiTensorPresentation.canonicalEquiv ℂ
      (fun i => ScalarTwist (!(conjugate i)) (H i))).toLinearMap

/-- Every quotient class satisfies the prescribed scalar and additive evaluation laws. -/
theorem mixedTensorQuotientFunctional_isMixedSemilinear (conjugate : ι → Bool)
    (q : PiTensorPresentation.Space ℂ (fun i => ScalarTwist (!(conjugate i)) (H i))) :
    IsMixedSemilinear conjugate
      (fun u : ∀ i, H i => mixedTensorQuotientFunctional conjugate q u) :=
  mixedInnerTensorFunctional_isMixedSemilinear (H := H) conjugate
    (PiTensorPresentation.canonicalEquiv ℂ _ q)

/-- A formal representative evaluates by the full finite sum with its original coefficients. -/
theorem mixedTensorQuotientFunctional_project (conjugate : ι → Bool)
    (E : PiTensorPresentation.Free ℂ (fun i => ScalarTwist (!(conjugate i)) (H i)))
    (u : ∀ i, H i) :
    mixedTensorQuotientFunctional conjugate (PiTensorPresentation.project ℂ _ E) u =
      E.sum (fun x c => c * ∏ i, if conjugate i then inner ℂ (u i) (show H i from x i)
        else inner ℂ (show H i from x i) (u i)) := by
  simp [mixedTensorQuotientFunctional, Finsupp.sum, sum_apply,
    mixedInnerTensorFunctional_tprod, smul_eq_mul]

/-- Representatives whose difference is in the relation span give the same sum. -/
theorem mixedTensorQuotientFunctional_representatives (conjugate : ι → Bool)
    (E E' : PiTensorPresentation.Free ℂ (fun i => ScalarTwist (!(conjugate i)) (H i)))
    (h : E - E' ∈ PiTensorPresentation.relationSpan ℂ
      (fun i => ScalarTwist (!(conjugate i)) (H i))) (u : ∀ i, H i) :
    E.sum (fun x c => c * ∏ i, if conjugate i then inner ℂ (u i) (show H i from x i)
      else inner ℂ (show H i from x i) (u i)) =
    E'.sum (fun x c => c * ∏ i, if conjugate i then inner ℂ (u i) (show H i from x i)
      else inner ℂ (show H i from x i) (u i)) := by
  rw [← mixedTensorQuotientFunctional_project conjugate E u,
    ← mixedTensorQuotientFunctional_project conjugate E' u]
  have he : PiTensorPresentation.project ℂ _ E = PiTensorPresentation.project ℂ _ E' :=
    (Submodule.Quotient.eq _).mpr h
  rw [he]

end LiteralQuotient

end NumStability.MultilinearForms
