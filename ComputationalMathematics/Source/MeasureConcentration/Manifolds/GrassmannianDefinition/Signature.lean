import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Defs

/-!
# The Grassmannian in projection-matrix coordinates

For `m ≤ n`, the Grassmannian `G(n,m)` of `m`-dimensional subspaces of `ℝⁿ` is represented by
the symmetric idempotent `n × n` matrices of trace `m`. The operator norm of the difference
of two such matrices is a metric on `G(n,m)` whose Borel σ-algebra is the coordinate
σ-algebra. There is exactly one probability measure on `G(n,m)` invariant under conjugation
by orthogonal matrices, and a measurable random subspace is invariant in distribution
exactly when its law is this measure.
-/

noncomputable section

universe u

open MeasureTheory

namespace NumStability.HDP.Contract.GrassmannianDefinition

open NumStability.HDP.Geometry.Grassmannian.Coordinates

/-- For all `m ≤ n`: the projection distance is a metric on `G(n,m)` with the coordinate
Borel σ-algebra; there is a unique orthogonally invariant probability `η` on `G(n,m)`; and a
measurable random subspace is orthogonally invariant in distribution if and only if its law
is `η`. -/
def Statement : Prop :=
  ∀ n m : ℕ, m ≤ n →
    (∃ metric : MetricSpace (Grassmannian n m),
      (∀ A B, @dist _ metric.toDist A B = Distance n A.val B.val) ∧
      @borel _ metric.toUniformSpace.toTopologicalSpace = rawMeasurableSpace n m) ∧
    ∃ η : Measure (Grassmannian n m),
      IsProbabilityMeasure η ∧
      Invariant n m η id ∧
      (∀ ν : Measure (Grassmannian n m), IsProbabilityMeasure ν →
        Invariant n m ν id → ν = η) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : Ω → Grassmannian n m),
        (Measurable E ∧ Invariant n m μ E) ↔
          (Measurable E ∧ Measure.map E μ = η)

end NumStability.HDP.Contract.GrassmannianDefinition
