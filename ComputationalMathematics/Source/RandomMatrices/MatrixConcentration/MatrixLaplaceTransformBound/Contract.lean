import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLaplaceTransformBound.Signature
import ComputationalMathematics.Source.RandomMatrices.MatrixConcentration.MatrixLaplaceTransformCoordinateNorm.Contract
import ComputationalMathematics.Analysis.Probability.Expectation.Bochner
import ComputationalMathematics.HDP.Matrix.RealSpectral.BernsteinBounds

/-!
# Proof of the Laplace transform bound with event measures

The bound follows from the real-valued formulation with Bochner integrals: the entrywise
expectations of the bounded matrices are their Bochner integrals, the measures of events are
finite, and for the integrable nonnegative function `exp(θ Y)` the Bochner integral and the
lower Lebesgue integral agree under `ENNReal.ofReal`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace NumStability.HDP.Contract.MatrixLaplaceTransformBound

open NumStability.HDP.Matrix.RealSpectral NumStability.LebesgueExpectation

theorem contract : Statement.{u} := by
  intro n N hn
  dsimp only
  intro Ω _ μ _ X K hm hsym hmean hb hind
  have hb' : ∀ i, ∀ᵐ ω ∂μ, NumStability.realMatrixOperatorNorm (X i ω) ≤ K := by
    simpa only [NumStability.realMatrixCoordinateOperatorNorm_eq] using hb
  have hmean' : ∀ i, (∫ ω, X i ω ∂μ) = 0 := by
    intro i
    rw [← coordinateExpectation_eq_integral ((actual_moments μ X hm hb' i).1)]
    exact hmean i
  obtain ⟨hY, hold⟩ := MatrixLaplaceTransformCoordinateNorm.contract.{u} n N hn Ω μ X K
    hm hsym hmean' hb hind
  refine ⟨hY, ?_⟩
  intro t ht θ hθ
  let Y : Ω → ℝ := fun ω => largestEigenvalue (∑ i, X i ω)
  let a : Ω → ℝ := fun ω => Real.exp (θ * Y ω)
  let A : Set Ω := {ω | t ≤ Y ω}
  let B : Set Ω := {ω | Real.exp (θ * t) ≤ a ω}
  obtain ⟨hA, hB, hint, hAB, hBbound, hAbound, hpos⟩ := hold t ht θ hθ
  have hmoment : ENNReal.ofReal (∫ ω, a ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (a ω) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos (θ * Y ω)).le)
  have hbound (E : Set Ω)
      (h : μ.real E ≤ Real.exp (-θ * t) * (∫ ω, a ω ∂μ)) :
      μ E ≤ ENNReal.ofReal (Real.exp (-θ * t)) * ∫⁻ ω, ENNReal.ofReal (a ω) ∂μ := by
    rw [← hmoment, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_toReal (measure_ne_top μ E)]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨hA, hB, hint, ?_, hbound B hBbound, hbound A hAbound, ?_⟩
  · exact (ENNReal.toReal_le_toReal (measure_ne_top μ A) (measure_ne_top μ B)).mp hAB
  · intro hθpos
    have hEq : A = B := (hpos hθpos).1
    exact ⟨hEq, congrArg μ hEq⟩

end NumStability.HDP.Contract.MatrixLaplaceTransformBound
