/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.QR.DependentConstruction
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.QRDependentConstructionSpec

/-! # QRDependent Construction -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem qrDependentConstruction : Specifications.qrDependentConstruction.{u} := by
  intro H _ _ _ n X hX
  exact NumStability.exists_qr_of_not_linearIndependent (𝕜 := ℂ) rfl X hX

end NumStability.OperatorTheory
