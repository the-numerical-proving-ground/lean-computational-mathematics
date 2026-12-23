/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorIdentitySpec

/-! # Tensor Identity -/

namespace NumStability.OperatorTheory

theorem tensorIdentity : Specifications.tensorIdentity := by
  intro H instNorm instInner instFinite
  exact TensorProduct.map_id

end NumStability.OperatorTheory
