import ComputationalMathematics.Analysis.MatrixAlgebra

/-!
# Frobenius norm

Thin source contract for the entrywise definition of the Frobenius
(Hilbert--Schmidt) norm of a real rectangular matrix.
-/

namespace NumStability.HDP.Contract

/-- the Frobenius norm is the square root of the
sum of the squares of all matrix entries. -/
theorem frobenius_norm_definition {m n : ℕ}
    (A : Fin m → Fin n → ℝ) :
    NumStability.frobNormRect A =
      Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  rfl

end NumStability.HDP.Contract
