/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Two real suprema for complex endomorphisms

Both formulas use the real supremum, which returns zero on the empty set.
Taking the supremum requires no choice of basis or continuity data. Bounds
and attainment may require additional hypotheses.
-/

set_option autoImplicit false

namespace NumStability.OperatorNumericalRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real supremum of the absolute quadratic values on unit vectors. -/
noncomputable def unitQuadraticSup (A : H → H) : ℝ :=
  sSup {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ‖inner ℂ x (A x)‖}

/-- The real supremum of the moduli of the eigenvalues. -/
noncomputable def eigenvalueRadius (A : H →ₗ[ℂ] H) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, Module.End.HasEigenvalue A μ ∧ r = ‖μ‖}

end NumStability.OperatorNumericalRadius
