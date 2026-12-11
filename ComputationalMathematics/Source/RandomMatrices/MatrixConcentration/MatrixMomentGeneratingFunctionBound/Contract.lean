import ComputationalMathematics.HDP.Matrix.RealSpectral.MomentGeneratingFunction
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixMomentGeneratingFunctionBound.Signature

/-!
# Proof of the moment generating function bound for a bounded random matrix

The statement is `MomentGeneratingFunction.integral_exp_le_exp_secondMoment_of_window`, valid on
every probability space, in every dimension and for both signs of `θ`; boundedness gives the
integrability of `X²` and `exp(θ X)`.
-/
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract

/-- The moment generating function bound `𝔼 exp(θ X) ≤ exp(g 𝔼 X²)` for a bounded, centered,
symmetric random matrix. -/
theorem matrix_mgf_bound : matrixMGFBoundStatement := by
  intro n
  dsimp only
  intro Ω mΩ μ hμ X K hm hsym hmean hK hb θ hwindow
  exact NumStability.HDP.Matrix.RealSpectral.MomentGeneratingFunction.integral_exp_le_exp_secondMoment_of_window
    μ hm hsym hmean hK hb θ hwindow

end NumStability.HDP.Contract
