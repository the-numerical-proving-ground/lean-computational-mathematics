/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.BiorthogonalSpec

/-! # Biorthogonal -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem biorthogonal : Specifications.biorthogonal.{u} := by
  classical
  constructor
  · intro H _ _ _ k X _ Y
    constructor
    · intro h
      ext i j
      simpa only [Matrix.of_apply, Matrix.one_apply] using h i j
    · intro h i j
      have hij := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => M i j) h
      simpa only [Matrix.of_apply, Matrix.one_apply] using hij
  · intro n k X Y _
    ext i j
    simp [PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      mul_comm]

end NumStability.OperatorTheory
