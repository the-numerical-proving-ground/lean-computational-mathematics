import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterBochnerExpectation.Signature
import ComputationalMathematics.HDP.Matrix.VarianceProxy

/-!
# Proof of the Ahlswede–Winter tail bound

The bound is the matrix Bernstein inequality with variance proxy `∑ᵢ ‖𝔼 Xᵢ²‖`
(`sum_variance_norm_bernstein_guarded`), valid for every finite family, every real bound `K`
and every `t ≥ 0`, including the degenerate case `D = 0`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.AhlswedeWinterBochnerExpectation
open NumStability.HDP.Matrix.RealSpectral
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

theorem contract : Statement.{u} := by
  intro n N hn Ω _ μ _ X K hm hsym hind hmean hb t ht
  exact NumStability.MatrixBernsteinGeneralLaw.Tail.VarianceProxy.sum_variance_norm_bernstein_guarded
    hn μ X K hm hsym hind hmean hb t ht

end NumStability.HDP.Contract.AhlswedeWinterBochnerExpectation
