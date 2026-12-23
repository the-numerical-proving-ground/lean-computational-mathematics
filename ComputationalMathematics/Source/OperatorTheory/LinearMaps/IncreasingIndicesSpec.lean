/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Defs

/-! # Increasing Indices specification -/

set_option autoImplicit false

namespace NumStability.OperatorTheory.Specifications

/-- Strictly increasing multi-indices for alternating tensors. -/
def increasingIndexSet (n k : ℕ) : Set (Fin k → Fin n) :=
  {I | StrictMono I}

end NumStability.OperatorTheory.Specifications
