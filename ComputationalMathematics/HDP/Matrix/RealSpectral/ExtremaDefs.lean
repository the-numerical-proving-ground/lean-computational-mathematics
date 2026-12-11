import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Real eigenvalue sets and their supremum

The set uses actual nonzero coordinate eigenvectors. The supremum is total as a
Lean function; maximum claims require separately proved nonemptiness and bounds.
-/
noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Matrix.RealSpectral

/-- Actual real eigenvalues with nonzero eigenvectors. -/
def realEigenvalueSet {n : ℕ} (A : RealMatrix n) : Set ℝ :=
  {z | ∃ v : Fin n → ℝ, v ≠ 0 ∧
    ∀ r : Fin n, (∑ s : Fin n, A r s * v s) = z * v r}

/-- The real supremum; interpreting it as a maximum needs domain guards. -/
def largestEigenvalue {n : ℕ} (A : RealMatrix n) : ℝ :=
  sSup (realEigenvalueSet A)

end NumStability.HDP.Matrix.RealSpectral
