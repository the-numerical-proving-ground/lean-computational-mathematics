/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Wedge Definitions -/

set_option autoImplicit false
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

noncomputable section

/-- Signed normalization coefficient of a permutation in the wedge expansion. -/
def wedgeCoefficient (k : ℕ) : ℂ :=
  (((Real.sqrt (Nat.factorial k : ℝ))⁻¹ : ℝ) : ℂ)

/-- Normalized alternating sum of elementary tensors. -/
def normalizedWedge {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [_finiteH : FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (x : Fin k → H) :
    PiTensorProduct ℂ (fun _ : Fin k => H) :=
  wedgeCoefficient k •
    ∑ σ : Equiv.Perm (Fin k),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) •
        PiTensorProduct.tprod ℂ (fun i : Fin k => x (σ i)))

end

end NumStability.OperatorTheory.Specifications
