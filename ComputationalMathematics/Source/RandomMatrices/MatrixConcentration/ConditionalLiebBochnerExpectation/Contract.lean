import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.ConditionalLiebBochnerExpectation.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.ConditionalIteration

/-!
# Proof of the conditional Lieb iteration with Bochner expectations

The statement is the conditional trace-MGF iteration
`ConditionalIteration.real_conditional_mgf_iteration`, which holds for every finite family of
bounded independent symmetric random matrices, conditioning on the tuple of earlier matrices.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.ConditionalLiebBochnerExpectation

theorem contract : conditionalLiebIterationStatement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hm hsym _ hb hind θ hθ
  exact NumStability.HDP.Matrix.RealSpectral.ConditionalIteration.real_conditional_mgf_iteration
    hn μ X K hm hsym hb hind θ hθ

end NumStability.HDP.Contract.ConditionalLiebBochnerExpectation
