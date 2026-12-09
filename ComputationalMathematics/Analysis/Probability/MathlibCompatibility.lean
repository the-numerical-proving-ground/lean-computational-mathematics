module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Probability compatibility for Mathlib 4.36

The project uses both the Poisson probability measure and its discrete mass
function. Derive the mass function from Mathlib's probability measure and
retain the expectation formula for the Boolean Bernoulli mass function.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The real-valued mass of the Poisson law at a natural number. -/
def poissonPMFReal (rate : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-rate) * (rate : ℝ) ^ n / n.factorial

theorem poissonPMFReal_nonneg {rate : ℝ≥0} {n : ℕ} : 0 ≤ poissonPMFReal rate n := by
  unfold poissonPMFReal
  positivity

theorem poissonPMFRealSum (rate : ℝ≥0) : HasSum (poissonPMFReal rate) 1 :=
  hasSum_one_poissonMeasure rate

/-- The discrete form of the Poisson probability measure. -/
def poissonPMF (rate : ℝ≥0) : PMF ℕ := (poissonMeasure rate).toPMF

theorem poissonPMF_apply (rate : ℝ≥0) (n : ℕ) :
    poissonPMF rate n = ENNReal.ofReal (poissonPMFReal rate n) :=
  poissonMeasure_singleton rate n

theorem poissonMeasure_eq_toMeasure (rate : ℝ≥0) :
    poissonMeasure rate = (poissonPMF rate).toMeasure :=
  (Measure.toPMF_toMeasure (poissonMeasure rate)).symm

end ProbabilityTheory

namespace PMF

/-- The real expectation of a Bernoulli indicator is its success probability. -/
theorem bernoulli_expectation {p : ℝ≥0} (hp : p ≤ 1) :
    ∫ value, cond value (1 : ℝ) 0 ∂(bernoulli p hp).toMeasure = p.toReal := by
  rw [integral_eq_sum]
  simp [Fintype.sum_bool, bernoulli_apply]

end PMF

namespace MeasureTheory.Measure

/-- A measurable pushforward of a probability measure is a probability measure. -/
theorem isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (_hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  inferInstance

end MeasureTheory.Measure
