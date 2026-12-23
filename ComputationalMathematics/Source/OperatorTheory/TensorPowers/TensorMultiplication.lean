/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorMultiplicationSpec

/-! # Tensor Multiplication -/

namespace NumStability.OperatorTheory

open NumStability.OperatorTheory.Specifications

theorem tensorMultiplication : Specifications.tensorMultiplication := by
  intro H _ _ _ A B C D
  exact (TensorProduct.map_comp A B C D).symm

end NumStability.OperatorTheory
