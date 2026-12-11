import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalLinearization
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual Frobenius matrix calculus for the orthogonality constraint, in every finite dimension. -/
noncomputable section
open scoped ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalConstraintCalculus
open OrthogonalLinearization
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra


/-- The continuous transpose map in the literal Frobenius norm. -/
def transposeCLM (n : ℕ) : Mat n →L[ℝ] Mat n :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

@[simp] theorem transposeCLM_apply (n : ℕ) (A : Mat n) :
    transposeCLM n A = A.transpose := rfl

/-- The actual strict derivative, globally, with no orthogonality premise. -/
theorem hasStrictFDerivAt_orthogonalityConstraint {n : ℕ} (A : Mat n) :
    HasStrictFDerivAt (fun B : Mat n => B.transpose * B)
      (orthogonalityLinearization A).toContinuousLinearMap A := by
  have ht : HasStrictFDerivAt (fun B : Mat n => B.transpose) (transposeCLM n) A :=
    (transposeCLM n).hasStrictFDerivAt
  have h := ht.mul'
    (hasStrictFDerivAt_id A)
  convert h using 1 <;> rfl

/-- The constraint is smooth of every order in the Frobenius norm. -/
theorem contDiff_orthogonalityConstraint (n : ℕ) :
    ContDiff ℝ ∞ (fun B : Mat n => B.transpose * B) :=
  (transposeCLM n).contDiff.mul contDiff_id

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalConstraintCalculus
