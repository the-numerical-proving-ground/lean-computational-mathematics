/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.QR.DependentMatrix
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.QRDependentConstruction
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.QRDependentMatrixSpec

/-! # QRDependent Matrix -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory

theorem qrDependentWithMatrix : Specifications.qrDependentWithMatrix.{u} := by
  refine ⟨qrDependentConstruction, ?_⟩
  intro n X hX
  obtain ⟨Q₀, R, hzero, hsteps, horthogonal, hspans, htriangular, hrows, hfirst,
    hcompletion, hproduct⟩ := NumStability.exists_matrix_qr_of_not_isUnit X hX
  exact ⟨Q₀, R, hzero, hsteps, horthogonal, hspans, htriangular, hrows, hfirst,
    hcompletion, fun Q _ hkeep => hproduct Q hkeep⟩

end NumStability.OperatorTheory
