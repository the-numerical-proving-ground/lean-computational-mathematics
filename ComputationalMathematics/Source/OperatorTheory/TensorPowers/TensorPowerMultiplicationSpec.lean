/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Tensor Power Multiplication specification -/

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Compatibility of repeated tensor actions with composition. -/
def tensorPowerMultiplication : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ), 0 < k →
    ∀ (A B : H →ₗ[ℂ] H),
      ((PiTensorProduct.map (fun _ : Fin k => A) :
          PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
            PiTensorProduct ℂ (fun _ : Fin k => H)).comp
        (PiTensorProduct.map (fun _ : Fin k => B))) =
      PiTensorProduct.map (fun _ : Fin k => A.comp B)

end NumStability.OperatorTheory.Specifications
