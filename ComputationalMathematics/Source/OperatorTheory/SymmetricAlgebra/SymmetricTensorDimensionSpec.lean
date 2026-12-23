/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorSpan
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Symmetric Tensor Dimension specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Notation for the dimension identity at a specified symmetric degree. -/
local macro "symmetricTensorDimensionAt " H:term:arg k:term:arg : term =>
  `(let n := Module.finrank ℂ $H
    let S := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin $k) $H))
    Fintype.card {f : Fin $k → Fin n // Monotone f} = Module.finrank ℂ S ∧
      Module.finrank ℂ S = (n + $k - 1).choose $k)

/-- Dimension of the symmetric tensor space, including the nullary power. -/
def symmetricTensorDimensionAllArity : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ), symmetricTensorDimensionAt H k

end NumStability.OperatorTheory.Specifications
