import ComputationalMathematics.Analysis.SingularValues.ApproximateIsometries

/-!
# Gram Deviation Norm Bounds specification

Source contract for the uniform two-sided Euclidean distortion bound obtained
from right-Gram operator-norm control.
-/

namespace NumStability.HDP.Contract

/-- under the approximate-isometry Gram-deviation
hypothesis, every vector is distorted by factors between `1 - δ` and
`1 + δ`. -/
theorem gram_deviation_norm_bounds {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hGram : NumStability.realMatrixOperatorNorm (A.transpose * A - 1) ≤
      max δ (δ ^ 2)) :
    NumStability.ApproximateIsometryBounds A δ :=
  NumStability.approximateIsometryBounds_of_gramDeviation A hδ.le hGram

end NumStability.HDP.Contract
