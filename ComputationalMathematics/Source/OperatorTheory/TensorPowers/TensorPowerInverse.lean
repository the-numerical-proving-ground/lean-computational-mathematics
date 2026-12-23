/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerInverseSpec
import ComputationalMathematics.Analysis.InnerProductSpace.TensorPowerInvertibility

/-! # Tensor Power Inverse -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem tensorPowerInverse : Specifications.tensorPowerInverse.{u} := by
  intro H _ _ _ k hk A
  refine ⟨NumStability.tensorPower_bijective_iff k hk A, ?_⟩
  intro e _
  rfl

end NumStability.OperatorTheory
