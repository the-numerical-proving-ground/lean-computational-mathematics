import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinInequality.Signature
import ComputationalMathematics.Analysis.MatrixBernstein.RealBernstein

/-!
# Proof of the matrix Bernstein inequality

The statement is `real_symmetric_norm_tail_bernstein_guarded`, the matrix Bernstein tail bound
for real symmetric random matrices, which also gives the tail probabilities in the degenerate
case.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.MatrixBernsteinGeneralLaw.Tail.RealSpecialization
open scoped BigOperators Matrix.Norms.Elementwise

/-- The matrix Bernstein inequality for bounded, centered, independent symmetric random
matrices. -/
theorem matrix_bernstein_inequality :
    matrixBernsteinInequalityStatement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hMeas hSym hIndep hMean hBound t ht
  exact real_symmetric_norm_tail_bernstein_guarded
    hn μ X K hMeas hSym hIndep hMean hBound t ht

end NumStability.HDP.Contract
