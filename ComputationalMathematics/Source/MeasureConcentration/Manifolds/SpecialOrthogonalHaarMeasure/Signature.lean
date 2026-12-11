import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusDefs
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Haar probability on `SO(n)`

For every `n ≥ 1`, including `n = 1`, the group `SO(n)` of real `n × n` orthogonal matrices
with determinant one, with the Borel σ-algebra of the unnormalized Frobenius distance, has a
unique probability measure invariant under left translations: `P(T E) = P(E)` for every
`T ∈ SO(n)` and every Borel set `E`. Nothing is asserted about sampling, volume or
concentration.
-/
noncomputable section
namespace NumStability.HDP.Contract.SpecialOrthogonalHaarMeasure
open MeasureTheory
open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius

/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

/-- Existence and uniqueness, for every `n ≥ 1`, of a probability on `SO(n)` invariant under
left translation of Borel sets. -/
def Statement : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃! P : Measure (SpecialOrthogonal n),
      IsProbabilityMeasure P ∧
        ∀ (T : SpecialOrthogonal n) (E : Set (SpecialOrthogonal n)),
          MeasurableSet E → P ((fun A : SpecialOrthogonal n => T * A) '' E) = P E

end NumStability.HDP.Contract.SpecialOrthogonalHaarMeasure
