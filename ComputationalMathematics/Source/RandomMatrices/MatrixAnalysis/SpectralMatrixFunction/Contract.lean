import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.SpectralMatrixFunction.Signature

/-!
# Spectral functions of real symmetric matrices: proof

The given orthonormal decomposition itself witnesses the spectral-image relation. Independence
of the decomposition, and existence and uniqueness of spectral images of symmetric matrices,
are proved in the real spectral library.
-/

namespace NumStability.HDP.Contract
/-- The finite spectral sum satisfies the defining spectral-image relation. -/
theorem spectral_matrix_function : spectralMatrixFunctionStatement := by
  intro n f X lam U h
  exact ⟨lam,U,h,rfl⟩
end NumStability.HDP.Contract
