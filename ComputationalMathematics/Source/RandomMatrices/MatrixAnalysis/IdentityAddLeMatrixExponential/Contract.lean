import ComputationalMathematics.HDP.Matrix.RealSpectral.ExponentialBounds
import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.IdentityAddLeMatrixExponential.Signature

/-!
# The bound `I + Z ≼ e^Z` for real symmetric matrices: proof

The scalar inequality holds on the whole real line. Applying it to the eigenvalues gives the
existence of the spectral exponential and the order bound for every spectral exponential of
any real symmetric matrix, with no positivity or norm restriction.
-/
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The scalar and matrix forms of `1 + z ≤ e^z`. -/
theorem identity_add_le_matrix_exponential : identityAddLeMatrixExponentialStatement := by
  constructor
  · intro z
    simpa only [add_comm] using Real.add_one_le_exp z
  · intro n Z hZ
    obtain ⟨E, hE, _⟩ := existsUnique_spectralImage n Z Real.exp hZ
    exact ⟨⟨E, hE⟩, fun E hE => ExponentialBounds.identity_add_le_spectralExp hE⟩

end NumStability.HDP.Contract
