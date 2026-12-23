/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorSpan
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Exterior Tensor Dimension specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Dimension and index count of the exterior basis in a fixed degree. -/
def exteriorTensorDimensionAt (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [_finiteH : FiniteDimensional ℂ H] (k : ℕ) : Prop :=
  let n := Module.finrank ℂ H
  let S := Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H))
  Fintype.card {f : Fin k → Fin n // StrictMono f} = Module.finrank ℂ S ∧
    Module.finrank ℂ S = n.choose k ∧ (k = n → Module.finrank ℂ S = 1) ∧
    (n < k → S = ⊥)

/-- Dimension formula for the alternating subspaces. -/
def exteriorTensorDimension : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ), 0 < k → exteriorTensorDimensionAt H k

end NumStability.OperatorTheory.Specifications
