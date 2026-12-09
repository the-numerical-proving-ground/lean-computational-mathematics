import ComputationalMathematics.Analysis.SingularValues.ApproximateIsometryConverse

/-!
# Singular Bounds Gram Converse specification

Source contract for the converse approximate-isometry estimate from extreme
singular-value bounds to right-Gram operator-norm control.
-/

namespace NumStability.HDP.Contract

/-- if the extreme singular values satisfy,
then the right Gram matrix differs from the identity by at most
`3 * max δ δ²` in operator norm. -/
theorem singular_bounds_gram_converse {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hSingular : NumStability.ExtremeSingularValueBounds A δ) :
    NumStability.realMatrixOperatorNorm (A.transpose * A - 1) ≤
      3 * max δ (δ ^ 2) :=
  NumStability.gramDeviation_le_three_max_of_extremeSingularValueBounds
    A hδ.le hSingular

end NumStability.HDP.Contract
