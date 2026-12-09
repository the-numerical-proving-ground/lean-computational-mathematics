import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.Lp
import ComputationalMathematics.Analysis.SingularValues.Realification

/-!
# Boyd Corrections BoydLocalStability

Canonical destination for material split out of
the related development by wave W10 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

namespace NormEstimation

open Filter Function

open scoped BigOperators Topology

/-- A two-dimensional nilpotent derivative with transient amplification. -/
noncomputable def TransientNilpotent :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (2 • ContinuousLinearMap.inl ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem TransientNilpotent_apply (x : ℝ × ℝ) :
    TransientNilpotent x = (2 * x.2, 0) := by
  simp [TransientNilpotent]

theorem TransientNilpotent_sq :
    TransientNilpotent ^ 2 = 0 := by
  ext <;> simp [pow_two, TransientNilpotent_apply]

theorem TransientNilpotent_norm_ge_two :
    (2 : ℝ) ≤ ‖TransientNilpotent‖ := by
  have h := TransientNilpotent.le_opNorm (0, 1)
  simpa [TransientNilpotent_apply] using h

/-- Finite discrepancy witness: a derivative can be power-stable (indeed,
nilpotent of index two) while failing `‖L‖ < 1` in the repository's default
norm.  Thus the adapted-norm bridge above is mathematically necessary. -/
theorem power_stable_not_default_norm_contraction_witness :
    TransientNilpotent ^ 2 = 0 ∧
      ¬ ‖TransientNilpotent‖ < 1 := by
  refine ⟨TransientNilpotent_sq, ?_⟩
  linarith [TransientNilpotent_norm_ge_two]

end NormEstimation
end NumStability
