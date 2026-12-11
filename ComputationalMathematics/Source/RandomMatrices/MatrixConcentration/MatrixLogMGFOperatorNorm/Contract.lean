import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLogMGFOperatorNorm.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.LogMGF

/-!
# Proof of the matrix log-MGF bound

The statement is the real log-MGF inequality `LogMGF.real_log_mgf`, which holds for every
bounded independent family of symmetric random matrices and every choice of spectral
logarithms.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MatrixLogMGFOperatorNorm

theorem contract : matrixLogMGFStatement.{u} := by
  intro n N hn _
  dsimp only
  intro Ω _ μ _ X K hm hsym _ hb hind θ hθ
  exact NumStability.HDP.Matrix.RealSpectral.LogMGF.real_log_mgf hn μ X K hm hsym hb hind θ hθ

end NumStability.HDP.Contract.MatrixLogMGFOperatorNorm
