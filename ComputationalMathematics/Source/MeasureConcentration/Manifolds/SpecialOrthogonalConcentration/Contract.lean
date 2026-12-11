import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalConcentration.Signature
import ComputationalMathematics.Source.MeasureConcentration.Manifolds.SpecialOrthogonalSquareExponentialBound.Contract

/-!
# Concentration on `SO(n)`: proof

The explicit Lipschitz constants are those of the Frobenius metric (`admissible_eq`), and a
pushforward equality is the same as a law statement for a measurable map, so the statement
is equivalent to `SpecialOrthogonalSquareExponentialBound.Statement`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.SpecialOrthogonalConcentration

open NumStability.HDP.Geometry.SpecialOrthogonal.Frobenius
open NumStability.HDP.Metric.LipschitzConstants

/-- The Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MetricSpace (SpecialOrthogonal n) := frobeniusMetric n
/-- The Borel σ-algebra of the Frobenius metric on `SO(n)`. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n

theorem admissible_eq (n : ℕ) (f : SpecialOrthogonal n → ℝ) :
    admissible n f = nonnegativeAdmissible f := by
  ext L
  change (0 ≤ L ∧ ∀ A B, |f A - f B| ≤ L * _) ↔
    (0 ≤ L ∧ ∀ A B, dist (f A) (f B) ≤ L * frobeniusDistance n A B)
  simp only [frobeniusDistance_eq, Real.dist_eq]

theorem statement_equivalence : Statement.{u} ↔ SpecialOrthogonalSquareExponentialBound.Statement.{u} := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro n hn Ω _ P _ X hX hLaw f hf
    simpa only [admissible_eq] using h n hn Ω P X hX hLaw.map_eq f ((admissible_eq n f).symm ▸ hf)
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro n hn Ω _ P _ X hX hMap f hf
    rw [admissible_eq] at hf ⊢
    exact h n hn Ω P X hX ⟨hX.aemeasurable, hMap⟩ f hf

theorem contract : Statement.{u} :=
  statement_equivalence.mpr SpecialOrthogonalSquareExponentialBound.contract

end NumStability.HDP.Contract.SpecialOrthogonalConcentration
