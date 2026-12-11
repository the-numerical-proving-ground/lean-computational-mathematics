import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinMixedTailEntrywiseExpectation.Equivalence
import ComputationalMathematics.HDP.Matrix.BernsteinMinTail
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds

/-!
# Proof of the mixed-tail matrix Bernstein inequality

The inequality holds with `c = 1 / 4`: in the formulation with Bochner integrals it is
`BernsteinMinTail.min_tail_guarded`, which also covers the degenerate cases, and it transfers
to entrywise expectations through the equivalence of the two kinds of expectation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.MatrixBernsteinMixedTailEntrywiseExpectation
open NumStability.HDP.Matrix.RealSpectral
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realMatrixEntrywiseNormedSpace (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMatrixBorelSigmaAlgebra (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realMatrixBorelSpaceStructure (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

theorem contract : Statement.{u} := by
  apply statement_iff_alternative.mpr
  simp only [MatrixBernsteinMixedTailBochnerExpectation.Statement,
    NumStability.realMatrixCoordinateOperatorNorm_eq]
  refine ⟨1/4, by norm_num, ?_⟩
  intro n N hn Ω _ μ _ X K hm hsym hind hmean hb
  have hmom := actual_moments μ X hm hb
  refine ⟨fun i => (hmom i).1, fun i => (hmom i).2, ?_⟩
  intro t ht
  exact NumStability.HDP.Matrix.BernsteinMinTail.min_tail_guarded hn μ X K hm hsym hind hmean hb t ht

end NumStability.HDP.Contract.MatrixBernsteinMixedTailEntrywiseExpectation
