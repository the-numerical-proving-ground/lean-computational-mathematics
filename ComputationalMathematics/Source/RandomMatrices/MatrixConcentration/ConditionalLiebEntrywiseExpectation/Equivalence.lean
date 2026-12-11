import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.ConditionalLiebEntrywiseExpectation.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.ConditionalLiebBochnerExpectation.Signature
import ComputationalMathematics.Analysis.Probability.Expectation.Bochner
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds

/-!
# Entrywise and Bochner expectations in the conditional Lieb iteration

The almost sure bounds make the matrices `Xᵢ` integrable, so their entrywise expectations are
their Bochner integrals; the integrability of `exp(θ Xᵢ)`, which is part of the conclusion,
identifies the two kinds of mean of the exponentials. Hence this formulation is equivalent to
the one with Bochner integrals and the Euclidean operator norm.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract.ConditionalLiebEntrywiseExpectation
open NumStability.HDP.Matrix.RealSpectral NumStability.LebesgueExpectation
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

theorem statement_equivalence : Statement.{u} ↔
    ConditionalLiebBochnerExpectation.conditionalLiebIterationStatement.{u} := by
  constructor
  · intro h n N hn
    dsimp only
    intro Ω _ μ _ X K hm hsym hmean hb hind θ hθ
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixCoordinateOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmom := actual_moments μ X hm hb
    have hmean' : ∀ i, coordinateExpectation μ (X i) = 0 := by
      intro i
      rw [coordinateExpectation_eq_integral (hmom i).1]
      exact hmean i
    have hr := h n N hn Ω μ X K hm hsym hmean' hb' hind θ hθ
    have he : ∀ i, coordinateExpectation μ (fun ω => matrixExp (θ • X i ω)) =
        ∫ ω, matrixExp (θ • X i ω) ∂μ :=
      fun i => coordinateExpectation_eq_integral (hr.1 i)
    dsimp only [matrixExp] at he
    simpa only [he, matrixExp, ConditionalLiebBochnerExpectation.matrixExp,
      earlierSigma, ConditionalLiebBochnerExpectation.earlierSigma,
      largestEigenvalue, ConditionalLiebBochnerExpectation.largestEigenvalue] using hr
  · intro h n N hn
    dsimp only
    intro Ω _ μ _ X K hm hsym hmean hb hind θ hθ
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmom := actual_moments μ X hm hb'
    have hmean' : ∀ i, (∫ ω, X i ω ∂μ) = 0 := by
      intro i
      rw [← coordinateExpectation_eq_integral (hmom i).1]
      exact hmean i
    have hr := h n N hn Ω μ X K hm hsym hmean' hb' hind θ hθ
    have he : ∀ i, coordinateExpectation μ (fun ω => matrixExp (θ • X i ω)) =
        ∫ ω, matrixExp (θ • X i ω) ∂μ :=
      fun i => coordinateExpectation_eq_integral (hr.1 i)
    dsimp only [matrixExp] at he
    simpa only [he, matrixExp, ConditionalLiebBochnerExpectation.matrixExp,
      earlierSigma, ConditionalLiebBochnerExpectation.earlierSigma,
      largestEigenvalue, ConditionalLiebBochnerExpectation.largestEigenvalue] using hr

end NumStability.HDP.Contract.ConditionalLiebEntrywiseExpectation
