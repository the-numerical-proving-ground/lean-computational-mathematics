/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.GramSchmidtSpec
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Lean.Elab.Tactic.Omega

/-! # Gram Schmidt -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem gramSchmidt : Specifications.gramSchmidt.{u} := by
  classical
  intro H _ _ _ n X hX
  refine ⟨InnerProductSpace.gramSchmidtNormed ℂ X,
    InnerProductSpace.gramSchmidtNormed_orthonormal hX, ?_⟩
  intro k hk hkn
  let last : Fin n := ⟨k - 1, by omega⟩
  have hprefix (Y : Fin n → H) :
      {x : H | ∃ i : Fin n, i.val < k ∧ Y i = x} = Y '' Set.Iic last := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      change i.val ≤ k - 1
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      change i.val ≤ k - 1 at hi
      omega
  rw [hprefix X, hprefix (InnerProductSpace.gramSchmidtNormed ℂ X),
    InnerProductSpace.span_gramSchmidtNormed X,
    InnerProductSpace.span_gramSchmidt_Iic ℂ X]

end NumStability.OperatorTheory
