/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorEigenvectors
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerEigenvectorSpec

/-! # Tensor Power Eigenvector -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory

theorem tensorPowerEigenvector : Specifications.tensorPowerEigenvector.{u} := by
  intro H _ _ _ k _ A α u hu
  have h := NumStability.piTensorProduct_hasEigenvector (fun _ : Fin k => A) α u hu
  exact ⟨Module.End.hasEigenvalue_of_hasEigenvector h, h⟩

end NumStability.OperatorTheory
