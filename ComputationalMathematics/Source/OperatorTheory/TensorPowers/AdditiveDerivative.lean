/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.AdditiveDerivativeSpec
import ComputationalMathematics.Analysis.InnerProductSpace.AdditiveTensorDerivative

/-! # Additive Derivative -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem additiveDerivative : Specifications.additiveDerivative := by
  intro H _ _ _ k hk A
  exact PiTensorProduct.hasDerivAt_tensorPower_identity A

end NumStability.OperatorTheory
