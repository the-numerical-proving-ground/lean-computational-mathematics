import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.NormEstimation.PNorm.PowerMethod.PNormPowerMethod
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Source.ConditionEstimation.Subgradients.Subgradient.PNormPowerMethod

/-!
# SubgradientInequality Basic

Canonical destination for material split out of
`NumStability.Algorithms.PNormPowerMethod` by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace NormEstimation

open scoped BigOperators

namespace PNormPair

variable {n : ℕ} (P : PNormPair n)

/-- ** Written with the source names `u`, `v`, and `g`,
the subgradient inequality for `F(x)=‖Ax‖ₚ` follows unconditionally for the
specific subgradient `g=Aᵀ dualp(Au)` used by the power method. -/
theorem subgradient_inequality (u v : Fin n → ℝ) :
    P.pN (P.yof u) + (∑ i : Fin n, P.zof u i * (v i - u i)) ≤
      P.pN (P.yof v) :=
  P.zof_isSubgradient u v

end PNormPair

namespace SmoothPNormPair

variable {n : ℕ} (S : SmoothPNormPair n)

/-- general `1 < p < ∞` source strength.**

The tangent with normal `z(u)=Aᵀ dualp(Au)` globally supports `‖A·‖_p`.
This is stronger than the displayed unit-ball specialization. -/
theorem subgradient_inequality (u v : Fin n → ℝ) :
    S.P.pN (S.P.yof u) +
      (∑ i : Fin n, S.P.zof u i * (v i - u i)) ≤
      S.P.pN (S.P.yof v) :=
  S.P.subgradient_inequality u v

end SmoothPNormPair
end NormEstimation
end NumStability
