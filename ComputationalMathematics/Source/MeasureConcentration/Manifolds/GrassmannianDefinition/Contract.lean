import ComputationalMathematics.Source.MeasureConcentration.Manifolds.GrassmannianDefinition.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Action

/-!
# The Grassmannian in projection-matrix coordinates: proof

The metric comes from `Canonical.exists_operator_metric_borel` and the invariant probability
from `Canonical.law`; uniqueness and the characterization of invariant random subspaces both
follow from `Canonical.invariant_iff_hasLaw`.
-/

noncomputable section

universe u

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract.GrassmannianDefinition

open NumStability.HDP.Geometry.Grassmannian.Coordinates
open NumStability.HDP.Geometry.Grassmannian.Coordinates.Canonical

theorem contract : Statement.{u} := by
  intro n m hmn
  refine ⟨exists_operator_metric_borel n m, law n m hmn, raw_law_probability n m hmn,
    law_invariant n m hmn, ?_, ?_⟩
  · intro ν hν hInvariant
    let : IsProbabilityMeasure ν := hν
    have hLaw := (Canonical.invariant_iff_hasLaw n m hmn ν id measurable_id).mp hInvariant
    simpa only [Measure.map_id] using hLaw.map_eq
  · intro Ω _ μ _ E
    constructor
    · rintro ⟨hE, hInvariant⟩
      exact ⟨hE, ((Canonical.invariant_iff_hasLaw n m hmn μ E hE).mp hInvariant).map_eq⟩
    · rintro ⟨hE, hMap⟩
      exact ⟨hE, (Canonical.invariant_iff_hasLaw n m hmn μ E hE).mpr ⟨hE.aemeasurable, hMap⟩⟩

end NumStability.HDP.Contract.GrassmannianDefinition
