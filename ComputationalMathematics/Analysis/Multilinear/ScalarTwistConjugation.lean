/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.Multilinear.ScalarTwist

/-! # Pointwise conjugation of mixed semilinear functionals -/

set_option autoImplicit false

namespace NumStability.MultilinearForms

/-- Conjugation interchanges the identity and conjugation scalar maps. -/
theorem star_mixedSlotScalar (conjugate : Bool) (a : ℂ) :
    star (mixedSlotScalar conjugate a) = mixedSlotScalar (!conjugate) a := by
  cases conjugate <;> simp [mixedSlotScalar]

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Pointwise conjugation interchanges the two scalar variances in every slot. -/
theorem IsMixedSemilinear.star {conjugate : ι → Bool} {f : (∀ i, V i) → ℂ}
    (hf : IsMixedSemilinear conjugate f) :
    IsMixedSemilinear (fun i => !conjugate i) (fun v => star (f v)) := by
  constructor
  · intro v i x y
    simp only [hf.1, star_add]
  · intro v i a x
    simp only [hf.2, smul_eq_mul, star_mul, star_mixedSlotScalar, mul_comm]

end NumStability.MultilinearForms
