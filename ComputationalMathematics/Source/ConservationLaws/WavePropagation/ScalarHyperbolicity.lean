/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Advection.ScalarAdvection
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.HyperbolicEigenbasisDecomposition

/-!
# Scalar hyperbolicity



equation is hyperbolic, with the scalar coefficient itself as its eigenvalue.
-/

namespace NumStability

/-- Every real scalar constant-coefficient equation is hyperbolic.  Its
one-by-one coefficient matrix has eigenvalue `speed` and the standard basis as
a corresponding real eigenbasis. -/
theorem scalarEquation_isHyperbolic (speed : ℝ) :
    IsHyperbolicMatrix
      (constantCoefficientScalarMatrix speed) := by
  refine ⟨fun _ => speed, Pi.basisFun ℝ (Fin 1), ?_⟩
  intro p
  funext i
  fin_cases p
  fin_cases i
  simp [constantCoefficientScalarMatrix, Matrix.mulVec, dotProduct,
    Pi.basisFun_apply]

end NumStability
