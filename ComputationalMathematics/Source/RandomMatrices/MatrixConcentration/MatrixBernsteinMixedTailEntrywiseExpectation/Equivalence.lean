import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinMixedTailEntrywiseExpectation.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixBernsteinMixedTailBochnerExpectation.Signature
import ComputationalMathematics.Analysis.Probability.Expectation.Bochner
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds

/-!
# Entrywise and Bochner expectations in the mixed-tail matrix Bernstein inequality

The almost sure bounds make `Xᵢ` and `Xᵢ²` integrable; for integrable matrices the entrywise
Lebesgue expectation equals the Bochner integral, and entrywise finiteness of first moments
follows from integrability. Hence the formulation with entrywise expectations is equivalent to
the one with Bochner integrals.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.MatrixBernsteinMixedTailEntrywiseExpectation
open NumStability.HDP.Matrix.RealSpectral
open NumStability.LebesgueExpectation
/-- Real `n × n` matrices as a normed real vector space (entrywise norm). -/
local instance realNS (n : ℕ) : NormedSpace ℝ (RealMatrix n) := Matrix.normedSpace
/-- The Borel σ-algebra on real `n × n` matrices. -/
local instance realMS (n : ℕ) : MeasurableSpace (RealMatrix n) := borel _
/-- Real `n × n` matrices with their Borel σ-algebra form a Borel space. -/
local instance realBS (n : ℕ) : BorelSpace (RealMatrix n) := ⟨rfl⟩

theorem statement_iff_alternative : Statement.{u} ↔ MatrixBernsteinMixedTailBochnerExpectation.Statement.{u} := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro n N hn
    dsimp only
    intro Ω _ μ _ X K hm hsym hind hmean hb
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmom := actual_moments μ X hm hb'
    have hmean' : ∀ i, coordinateExpectation μ (X i) = 0 := by
      intro i
      rw [coordinateExpectation_eq_integral (hmom i).1]
      exact hmean i
    obtain ⟨_, _, ht⟩ := h n N hn Ω μ X K hm hsym hind hmean' hb
    refine ⟨fun i => (hmom i).1, fun i => (hmom i).2, ?_⟩
    intro t ht0
    have he : ∀ i, coordinateExpectation μ (fun ω => (X i ω)^2) = ∫ ω, (X i ω)^2 ∂μ :=
      fun i => coordinateExpectation_eq_integral (hmom i).2
    simpa only [he] using ht t ht0
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro n N hn
    dsimp only
    intro Ω _ μ _ X K hm hsym hind hmean hb
    have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
      simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
    have hmom := actual_moments μ X hm hb'
    have hmean' : ∀ i, (∫ ω, X i ω ∂μ) = 0 := by
      intro i
      rw [← coordinateExpectation_eq_integral (hmom i).1]
      exact hmean i
    obtain ⟨_, _, ht⟩ := h n N hn Ω μ X K hm hsym hind hmean' hb
    refine ⟨?_, ?_, ?_⟩
    · intro i r s
      exact finiteFirstMoment_of_integrable (((hmom i).1.eval r).eval s)
    · intro i r s
      exact finiteFirstMoment_of_integrable (((hmom i).2.eval r).eval s)
    · intro t ht0
      have he : ∀ i, coordinateExpectation μ (fun ω => (X i ω)^2) = ∫ ω, (X i ω)^2 ∂μ :=
        fun i => coordinateExpectation_eq_integral (hmom i).2
      simpa only [he] using ht t ht0

end NumStability.HDP.Contract.MatrixBernsteinMixedTailEntrywiseExpectation
