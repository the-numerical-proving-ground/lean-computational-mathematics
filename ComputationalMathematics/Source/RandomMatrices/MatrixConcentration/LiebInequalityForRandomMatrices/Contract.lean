import ComputationalMathematics.HDP.Matrix.RealSpectral.LiebJensen
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.LiebInequalityForRandomMatrices.Signature

/-!
# Proof of Lieb's inequality for random symmetric matrices

The inequality, the positive definiteness of `𝔼 exp(Z)` and the integrability of
`tr exp(H + Z)` come from `LiebJensen.integral_trace_exp_add_le`. The spectral logarithm and
exponential exist by the real spectral theorem, and the trace of a spectral image does not
depend on the chosen spectral decomposition (`LiebTrace.image_trace_eq`).
-/
namespace NumStability.HDP.Contract
open MeasureTheory
open NumStability.HDP.Matrix.RealSpectral

/-- Lieb's inequality for random real symmetric matrices with integrable exponential. -/
theorem lieb_inequality_random_matrix : liebInequalityRandomMatrixStatement := by
  intro n
  dsimp only
  intro Ω mΩ μ hμ H Z hH _hm hZ hZi
  obtain ⟨hPSD, hUnit, hInt, hBound⟩ := LiebJensen.integral_trace_exp_add_le μ hH hZ hZi
  refine ⟨hPSD, hUnit, hInt, ?_, ?_⟩
  · obtain ⟨L, hL, _⟩ := existsUnique_spectralImage n _ Real.log hPSD.1
    have hLsym : RawSymmetric L := by
      obtain ⟨lam, U, _, rfl⟩ := hL
      exact rawSpectralSum_symmetric Real.log lam U
    have hSum : RawSymmetric (H + L) := by
      intro r s
      change H r s + L r s = H s r + L s r
      rw [hH r s, hLsym r s]
    obtain ⟨E, hE, _⟩ := existsUnique_spectralImage n (H + L) Real.exp hSum
    exact ⟨L, E, hL, hE⟩
  · intro L E hL hE
    rw [LiebTrace.image_trace_eq hL hE]
    exact hBound

end NumStability.HDP.Contract
