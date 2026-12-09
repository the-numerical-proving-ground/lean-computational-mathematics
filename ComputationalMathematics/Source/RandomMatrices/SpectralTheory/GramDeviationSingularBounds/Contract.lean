import ComputationalMathematics.Source.RandomMatrices.SpectralTheory.SingularBoundsFromGramDeviation.Contract

/-!
# Gram Deviation Singular Bounds specification

Source contract for the extreme-singular-value consequence of the
approximate-isometry Gram-deviation bound.
-/

namespace NumStability.HDP.Contract

/-- under the approximate-isometry Gram-deviation
hypothesis, the smallest and largest singular values lie between `1 - δ` and
`1 + δ`. -/
theorem gram_deviation_singular_bounds {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hGram : NumStability.realMatrixOperatorNorm (A.transpose * A - 1) ≤
      max δ (δ ^ 2)) :
    NumStability.ExtremeSingularValueBounds A δ :=
  (singular_bounds_from_gram_deviation A hδ hGram).2

end NumStability.HDP.Contract
