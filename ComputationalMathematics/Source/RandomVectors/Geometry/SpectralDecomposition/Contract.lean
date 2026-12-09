import ComputationalMathematics.Source.RandomVectors.Geometry.SpectralDecomposition.Signature

/-! contract for the spectral decomposition in. -/

noncomputable section

namespace NumStability.HDP.Contract

set_option maxRecDepth 1024 in
/-- a real symmetric positive-semidefinite matrix
has an orthonormal diagonalization and nonnegative eigenvalues. -/
theorem spectral_decomposition :
    spectral_decomposition__contract_type := by
  intro n M hM
  refine ⟨?_, ?_, ?_⟩
  · exact hM.1.spectral_theorem
  · exact hM.eigenvalues_nonneg
  · exact hM.1.eigenvalues₀_antitone

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen spectral-decomposition signature. -/
theorem spectral_decomposition__contract :
    spectral_decomposition__contract_type :=
  spectral_decomposition


end NumStability.HDP.Contract
