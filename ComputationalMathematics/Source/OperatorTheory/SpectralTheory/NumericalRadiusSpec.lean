/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.LinearRadii
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # Numerical Radius specification -/

set_option autoImplicit false
universe u
noncomputable section

namespace NumStability.OperatorTheory

/-- Supremum of the moduli of values of the numerical range. -/
def numericalRadius {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) : ℝ :=
  NumStability.OperatorNumericalRadius.unitQuadraticSup (fun x => A x)

namespace Specifications

end Specifications
end NumStability.OperatorTheory
