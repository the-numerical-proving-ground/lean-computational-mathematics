import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.SymmetricOperatorNormEigenvalueExtrema.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaBasic

/-!
# Operator norm of a real symmetric matrix through its eigenvalues: proof

Orthonormal spectral data exist. For each orthonormal spectral decomposition the maximum
absolute eigenvalue is attained and equals both the Euclidean operator norm and the larger of
the largest eigenvalues of `A` and `-A`, in every positive dimension.
-/
noncomputable section
namespace NumStability.HDP.Contract.SymmetricOperatorNormEigenvalueExtrema
open NumStability.HDP.Matrix.RealSpectral

/-- The eigenvalue description of the operator norm of a real symmetric matrix. -/
theorem contract : symmetricOperatorNormExtremaStatement := by
  intro n hn A hA
  refine ⟨exists_raw_data A hA, ?_⟩
  intro lam U h
  refine ⟨?_, euclidean_operator_norm_eq_sup_abs hn h, sup_abs_eq_two_extrema hn h⟩
  have hne : (Set.range (fun i => |lam i|)).Nonempty :=
    ⟨|lam ⟨0, hn⟩|, ⟨⟨0, hn⟩, rfl⟩⟩
  exact hne.csSup_mem (Set.finite_range _)

end NumStability.HDP.Contract.SymmetricOperatorNormEigenvalueExtrema
