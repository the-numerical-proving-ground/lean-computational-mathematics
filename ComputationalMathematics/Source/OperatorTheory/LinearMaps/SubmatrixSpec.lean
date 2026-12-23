/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.IncreasingIndicesSpec

/-! # Submatrix specification -/

set_option autoImplicit false

namespace NumStability.OperatorTheory.Specifications

/-- Submatrix selected by two strictly increasing index tuples. -/
def increasingSubmatrix {n k : ℕ} (_hk : 0 < k)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (I J : increasingIndexSet n k) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.submatrix A I.val J.val

end NumStability.OperatorTheory.Specifications
