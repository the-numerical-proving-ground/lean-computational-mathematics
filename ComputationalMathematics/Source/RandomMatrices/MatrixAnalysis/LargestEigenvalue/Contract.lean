import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.LargestEigenvalue.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaBasic

/-!
# The largest eigenvalue of a real symmetric matrix: proof

In positive dimension the set of real eigenvalues is finite and nonempty, so its supremum is
attained. Every orthonormal spectral decomposition lists exactly these eigenvalues and hence
computes the maximum.
-/
noncomputable section
namespace NumStability.HDP.Contract.LargestEigenvalue
open NumStability.HDP.Matrix.RealSpectral

/-- Characterization of the largest eigenvalue through the eigenvalue set and through every
orthonormal spectral decomposition. -/
theorem largest_eigenvalue_characterization : largestEigenvalueCharacterizationStatement := by
  intro n hn A hA
  have hp := raw_eigenvalue_set_properties hn A hA
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
    exists_raw_data A hA, ?_⟩
  intro lam U h
  exact ⟨raw_eigenvalue_set_eq_range h, largest_eigenvalue_eq_sup_range h,
    (raw_list_max_properties hn h).1, (raw_list_max_properties hn h).2⟩

end NumStability.HDP.Contract.LargestEigenvalue
