/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Multilinear.ScalarTwist

/-!
# Whole-value conjugation of complex multilinear forms

Conjugating the output converts separately conjugate-linear forms to ordinary
multilinear forms. The two conversions are inverse and conjugate the scalar
multiplying the entire form.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability.MultilinearForms

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Whole-value conjugation takes a conjugate-multilinear form to an ordinary one. -/
private def conjugateFormToOrdinary
    (F : MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (V i)) ℂ) :
    MultilinearMap (RingHom.id ℂ) V ℂ :=
  MultilinearMap.mk' (fun x => star (F x))
    (by
      intro m i x y
      change star (F (Function.update m i (x + y))) =
        star (F (Function.update m i x)) + star (F (Function.update m i y))
      exact (congrArg (fun z : ℂ => star z) (F.map_update_add m i x y)).trans
        (star_add _ _))
    (by
      intro m i a x
      have h := F.map_update_smul m i (star a) x
      change F (Function.update m i (star (star a) • x)) =
        star a • F (Function.update m i x) at h
      rw [star_star] at h
      change star (F (Function.update m i (a • x))) = a • star (F (Function.update m i x))
      rw [h]
      simp [smul_eq_mul])

/-- Conjugation in the other direction uses the original scalar twist in each argument. -/
private def ordinaryFormToConjugate (F : MultilinearMap (RingHom.id ℂ) V ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (V i)) ℂ :=
  MultilinearMap.mk' (fun x => star (F x))
    (by
      intro m i x y
      change star (F (Function.update m i (x + y))) =
        star (F (Function.update m i x)) + star (F (Function.update m i y))
      exact (congrArg (fun z : ℂ => star z) (F.map_update_add m i x y)).trans
        (star_add _ _))
    (by
      intro m i a x
      let x' : V i := x
      let m' : ∀ j, V j := m
      have ht : (show V i from (a • x : ScalarTwist true (V i))) = star a • x' :=
        scalarTwist_smul true a x
      change star (F (Function.update m' i (show V i from (a • x : ScalarTwist true (V i))))) =
        a • star (F (Function.update m' i x'))
      rw [ht, F.map_update_smul]
      simp [smul_eq_mul])

/-- The two actual pointwise conjugation maps are inverse semilinear maps. -/
def conjugateMultilinearEquiv :
    MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (V i)) ℂ ≃ₛₗ[starRingEnd ℂ]
      MultilinearMap (RingHom.id ℂ) V ℂ where
  toFun := conjugateFormToOrdinary
  invFun := ordinaryFormToConjugate
  left_inv F := by
    ext x
    exact star_star (F x)
  right_inv F := by
    ext x
    exact star_star (F x)
  map_add' F G := by
    ext x
    exact star_add (F x) (G x)
  map_smul' a F := by
    ext x
    change star (a * F x) = star a * star (F x)
    simp

/-- The equivalence conjugates the actual functional value on the original inputs. -/
theorem conjugateMultilinearEquiv_apply
    (F : MultilinearMap (RingHom.id ℂ) (fun i => ScalarTwist true (V i)) ℂ) (x : ∀ i, V i) :
    conjugateMultilinearEquiv F x = star (F x) := rfl

end NumStability.MultilinearForms
