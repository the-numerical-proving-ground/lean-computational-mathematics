/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorAdjointMatrixSpec

/-! # Tensor Adjoint Matrix -/

namespace NumStability.OperatorTheory

theorem tensorAdjointInCoordinates : Specifications.tensorAdjointInCoordinates := by
  intro n A B
  exact Matrix.conjTranspose_kronecker A B

end NumStability.OperatorTheory
