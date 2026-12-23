/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.SchurCoordinates
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Schur Factored specification -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory.Specifications

open SchurCoordinates

namespace Schur

/-- Invariance of each initial span of an ordered basis. -/
def invariantPrefixes {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (A : H →ₗ[ℂ] H) (Y : OrthonormalBasis (Fin n) ℂ H) : Prop :=
  ∀ (k : Fin (n + 1)) (x : H),
    x ∈ Submodule.span ℂ ((fun i : Fin n => Y i) '' {i : Fin n | i.val < k.val}) →
    A x ∈ Submodule.span ℂ ((fun i : Fin n => Y i) '' {i : Fin n | i.val < k.val})

end Schur

end NumStability.OperatorTheory.Specifications
