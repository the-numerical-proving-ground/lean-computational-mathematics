import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix

/-!
# Coordinate action of a real matrix's continuous linear map

The continuous realization acts by ordinary matrix multiplication in every
rectangular dimension, including zero-dimensional domains and codomains.
-/

noncomputable section

namespace NumStability

/-- Continuous realization preserves the Euclidean matrix action. -/
theorem realMatrixContinuousLinearMap_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    realMatrixContinuousLinearMap A x = WithLp.toLp 2 (A.mulVec x.ofLp) := by
  rfl

/-- Each coordinate of the continuous matrix action is the usual finite dot product. -/
theorem realMatrixContinuousLinearMap_apply_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (realMatrixContinuousLinearMap A x) i = ∑ j : Fin n, A i j * x j := by
  rfl

end NumStability
