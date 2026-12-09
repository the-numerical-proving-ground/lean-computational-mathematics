import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.NormEstimation.PNorm.Rectangular.BoydInterface
import ComputationalMathematics.Algorithms.NormEstimation.PNorm.Rectangular.PNormRectangular
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.Lp
import ComputationalMathematics.Analysis.SingularValues.Realification

/-!
# NumStability Algorithms NormEstimation PNorm PowerMethod BoydConcrete

Canonical destination for material split out of
the related development by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace NormEstimation

open Filter Function Set

open scoped BigOperators Topology

/-- Starting the literal trace at its `r`th iterate is the
tail of the original trace. -/
theorem rectPNormPair_xseq_shift_add {m n : ℕ} (P : RectPNormPair m n)
    (x0 : Fin n → ℝ) (r k : ℕ) :
    P.xseq (P.xseq x0 r) k = P.xseq x0 (r + k) := by
  rw [rectPNormPair_xseq_eq_iterate, rectPNormPair_xseq_eq_iterate,
    rectPNormPair_xseq_eq_iterate]
  rw [Nat.add_comm, Function.iterate_add_apply]

end NormEstimation
end NumStability
