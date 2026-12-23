/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.IncreasingIndicesSpec

/-! # Nondecreasing Indices specification -/

set_option autoImplicit false

namespace NumStability.OperatorTheory.Specifications

/-- Weakly increasing indices for symmetric tensor coordinates. -/
def nondecreasingIndexSet (n k : ℕ) : Set (Fin k → Fin n) :=
  {I | Monotone I}

end NumStability.OperatorTheory.Specifications
