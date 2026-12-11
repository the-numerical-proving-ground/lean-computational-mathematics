import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.LiebTraceConcavity.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.LiebTrace

/-!
# Lieb's trace concavity for real symmetric matrices: proof

Convex combinations of positive definite matrices are positive definite, all six spectral
images exist, and the real spectral form of Lieb's concavity theorem gives the trace inequality
for every choice of them. Both endpoints of the interval and the trivial dimension are covered.
-/

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- Concavity of `X ↦ tr exp (H + log X)` on real positive definite matrices. -/
theorem lieb_trace_concavity_real : liebTraceConcavityRealStatement := by
  intro n H X Y hH hX hXu hY hYu t ht0 ht1
  have hb : 0 ≤ 1 - t := by linarith
  have hab : t + (1 - t) = 1 := by ring
  refine ⟨LiebTrace.positive_definite_combination hX hXu hY hYu ht0 hb hab,
    LiebTrace.exists_spectral_images hH hX hY t (1 - t), ?_⟩
  intro LX LY LZ EX EY EZ hLX hLY hLZ hEX hEY hEZ
  exact LiebTrace.spectral_images_concavity hH hX hXu hY hYu ht0 hb hab
    hLX hLY hLZ hEX hEY hEZ

end NumStability.HDP.Contract
