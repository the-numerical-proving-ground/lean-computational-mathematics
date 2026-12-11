import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Existence of medians

Every measurable real random variable `Y` on any probability space has a median `M`:
`P(Y ≤ M) ≥ 1/2` and `P(Y ≥ M) ≥ 1/2`, with probabilities in `[0, ∞]`. No
integrability, continuity, injectivity or atomlessness assumption is needed.
Medians are not unique in general, and no uniqueness is claimed.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.MedianExistence
open MeasureTheory

/-- Every measurable real random variable has a median, without any moment
assumption. -/
def Statement : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ), Measurable Y →
      ∃ M : ℝ,
        (1 / 2 : ENNReal) ≤ P {ω | Y ω ≤ M} ∧
        (1 / 2 : ENNReal) ≤ P {ω | M ≤ Y ω}

end NumStability.HDP.Contract.MedianExistence
