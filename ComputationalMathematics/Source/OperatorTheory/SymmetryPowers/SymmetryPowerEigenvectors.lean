/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerEigenvectorsSpec
import ComputationalMathematics.Analysis.TensorProduct.NormalizedEigenvectors

/-! # Symmetry Power Eigenvectors -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

theorem symmetricPowerEigenvector : Specifications.symmetricPowerEigenvector.{u} := by
  intro H _ _ _ k _ A α x h
  exact PiTensorProduct.symmetricTensorMap_normalizedEigenvector A α x
    (fun i => (h i).1) (fun i => (h i).2)

theorem exteriorPowerEigenvector : Specifications.exteriorPowerEigenvector.{u} := by
  intro H _ _ _ k _ A α x h hx
  exact PiTensorProduct.exteriorTensorMap_normalizedEigenvector A α x hx (fun i => (h i).2)

end NumStability.OperatorTheory
