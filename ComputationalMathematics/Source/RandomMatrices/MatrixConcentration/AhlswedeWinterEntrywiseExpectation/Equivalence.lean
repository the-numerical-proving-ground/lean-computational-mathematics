import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterEntrywiseExpectation.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.AhlswedeWinterCoordinateOperatorNorm.Signature
import ComputationalMathematics.Analysis.Probability.Expectation.Bochner
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds

/-!
# Entrywise and Bochner expectations in the Ahlswede–Winter bound

Measurable random matrices that are almost surely bounded have integrable first and second
moments, and for integrable matrices the entrywise Lebesgue expectation equals the Bochner
integral. Hence the formulation with entrywise expectations is equivalent to the formulation
with Bochner integrals and the coordinate operator norm.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace NumStability.HDP.Contract.AhlswedeWinterEntrywiseExpectation
open NumStability.HDP.Matrix.RealSpectral NumStability.LebesgueExpectation
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

theorem statement_equivalence : Statement.{u} ↔ AhlswedeWinterCoordinateOperatorNorm.Statement.{u} := by
  constructor
  · intro h n N hn
    dsimp only
    intro Ω _ μ _ X K hm hsym hind hmean hb
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmom := actual_moments μ X hm hb'
    have hmean' : ∀ i, coordinateExpectation μ (X i) = 0 := by
      intro i
      rw [coordinateExpectation_eq_integral (hmom i).1]
      exact hmean i
    have he : ∀ i, coordinateExpectation μ (fun ω => (X i ω)^2) = ∫ ω, (X i ω)^2 ∂μ :=
      fun i => coordinateExpectation_eq_integral (hmom i).2
    intro t ht
    simpa only [he] using h n N hn Ω μ X K hm hsym hind hmean' hb t ht
  · intro h n N hn
    dsimp only
    intro Ω _ μ _ X K hm hsym hind hmean hb
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmom := actual_moments μ X hm hb'
    have hmean' : ∀ i, (∫ ω, X i ω ∂μ) = 0 := by
      intro i
      rw [← coordinateExpectation_eq_integral (hmom i).1]
      exact hmean i
    have he : ∀ i, coordinateExpectation μ (fun ω => (X i ω)^2) = ∫ ω, (X i ω)^2 ∂μ :=
      fun i => coordinateExpectation_eq_integral (hmom i).2
    intro t ht
    simpa only [he] using h n N hn Ω μ X K hm hsym hind hmean' hb t ht

end NumStability.HDP.Contract.AhlswedeWinterEntrywiseExpectation
