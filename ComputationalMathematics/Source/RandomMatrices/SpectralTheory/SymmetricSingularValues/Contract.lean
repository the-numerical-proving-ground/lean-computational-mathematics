import ComputationalMathematics.Analysis.SingularValues.Symmetric

/-!
# Symmetric-matrix singular values

Source-correspondence contract for the symmetric-matrix specialization in

-/

namespace NumStability.HDP.Contract

/-- for a real symmetric matrix, the singular values are the
absolute values of its eigenvalues, and both left and right singular vectors
are eigenvectors of the matrix. -/
theorem symmetric_singular_values {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∃ (eigenvalue singularValue : Fin n → ℝ)
      (leftVector rightVector : Fin n → EuclideanSpace ℝ (Fin n)),
      NumStability.IsSymmetricRealMatrixSVD A eigenvalue singularValue
        leftVector rightVector :=
  NumStability.exists_isSymmetricRealMatrixSVD A hA

end NumStability.HDP.Contract
