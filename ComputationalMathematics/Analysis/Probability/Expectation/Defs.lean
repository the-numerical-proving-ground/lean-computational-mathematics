import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Real expectations from nonnegative integrals

These formulas expose the positive and negative parts of a real expectation.
The accompanying finite absolute moment condition gives their ordinary finite
Lebesgue interpretation. Coordinate expectations apply the same formula to
each entry of a function-valued random variable.
-/

noncomputable section

open MeasureTheory

namespace NumStability.LebesgueExpectation

/-- Finiteness of the first absolute moment, expressed with a nonnegative integral. -/
def FiniteFirstMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) < ⊤

/-- Positive-part minus negative-part formula for a finite real expectation. -/
def expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ).toReal -
    (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ).toReal

/-- Apply the real expectation formula separately to every coordinate. -/
def coordinateExpectation {Ω ι κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ι → κ → ℝ) : ι → κ → ℝ :=
  fun r s => expectation μ (fun ω => X ω r s)

end NumStability.LebesgueExpectation
