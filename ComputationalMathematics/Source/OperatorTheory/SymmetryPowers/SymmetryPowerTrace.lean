/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerTraceSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerTrace

/-! # Symmetry Power Trace -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

theorem symmetricPowerTrace : Specifications.symmetricPowerTrace := by
  intro H _ _ _ k _ A
  exact PiTensorProduct.trace_symmetricTensorMap_eq_sum_eigenvalue_products k A

end NumStability.OperatorTheory
