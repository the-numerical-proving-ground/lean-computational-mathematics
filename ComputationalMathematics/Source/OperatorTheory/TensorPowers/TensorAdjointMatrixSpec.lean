/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Tensor Adjoint Matrix specification -/

namespace NumStability.OperatorTheory.Specifications

/-- Coordinate formula for the adjoint of a tensor product operator. -/
def tensorAdjointInCoordinates : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    (Matrix.kronecker A B).conjTranspose =
      Matrix.kronecker A.conjTranspose B.conjTranspose

end NumStability.OperatorTheory.Specifications
