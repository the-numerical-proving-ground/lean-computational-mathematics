/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace

/-! # Intrinsic Frobenius Comparison specification -/

set_option autoImplicit false
open scoped Matrix.Norms.Frobenius
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Comparisons between the operator, trace and Frobenius norms. -/
noncomputable def operatorTraceFrobeniusComparison : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    let t := LinearMap.trace ℂ H ((LinearMap.adjoint A).comp A)
    ‖A.toContinuousLinearMap‖ ≤ Real.sqrt t.re ∧
      Real.sqrt t.re ≤ Real.sqrt (Module.finrank ℂ H : ℝ) * ‖A.toContinuousLinearMap‖

end NumStability.OperatorTheory.Specifications
