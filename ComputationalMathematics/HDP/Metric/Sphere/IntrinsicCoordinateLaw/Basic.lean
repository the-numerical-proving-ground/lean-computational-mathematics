import ComputationalMathematics.HDP.Metric.Sphere.IntrinsicCoordinateLaw.Defs
import ComputationalMathematics.HDP.Metric.Sphere.CoordinateLaw

/-!
# Uniqueness of the rotation-invariant law on the unit sphere

A rotation-invariant random unit vector in coordinates has the canonical uniform law; hence any two
invariant realizations have the same law, and the uniform probability is the unique invariant
probability on the unit vectors.
-/

noncomputable section
universe u v
open MeasureTheory ProbabilityTheory
namespace NumStability.HDP.Metric.Sphere.IntrinsicCoordinates
open NumStability.HDP.Metric.Sphere NumStability.HDP.Vector.Spherical

/-- The removed canonical-law conclusion remains available separately. -/
theorem canonical_law_of_invariant {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω))
    (hInv : Invariant n μ X) : HasLaw X (Coordinates.coordinateUniformLaw n) μ :=
  (Coordinates.invariant_iff_hasLaw n hn μ X hX hunit).mp hInv

theorem invariant_realizations_same_law : InvariantRealizationsSameLaw.{u,v} := by
  intro n hn Ω mΩ μ hμ X hX hunit hInv Ω' mΩ' ν hν Y hY hyunit hyInv
  exact (canonical_law_of_invariant n hn μ X hX hunit hInv).map_eq.trans
    (canonical_law_of_invariant n hn ν Y hY hyunit hyInv).map_eq.symm

/-- For the same actual realization, the explicit constructed law and the
intrinsic uniqueness characterization are equivalent. No tail premise appears. -/
theorem fixed_model_law_equivalence {Ω : Type u} [MeasurableSpace Ω]
    (n : ℕ) (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Vec n) (hX : Measurable X) (hunit : ∀ ω, Unit n (X ω))
    (hInv : Invariant n μ X) :
    HasLaw X (Coordinates.coordinateUniformLaw n) μ ↔ UniqueLaw n μ X := by
  constructor
  · intro hLaw Ω' mΩ' ν hν Y hY hyunit hyInv
    exact hLaw.map_eq.trans
      (canonical_law_of_invariant n hn ν Y hY hyunit hyInv).map_eq.symm
  · intro _
    exact canonical_law_of_invariant n hn μ X hX hunit hInv

/-- Construction-free type; the proof can use an existing sphere model. -/
theorem unique_invariant_unit_probability : UniqueInvariantUnitProbability := by
  intro n hn
  let f : Coordinates.MSphere n → UnitSphere n := fun x =>
    ⟨Coordinates.coordinates n x.val, Coordinates.metricSphere_coordinates_unit n x⟩
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    exact (Coordinates.measurableEmbedding_coordinates_metric n).measurable
  let : IsProbabilityMeasure (@uniformUnitSphereMeasure n) :=
    uniformUnitSphereMeasure_isProbabilityMeasure hn
  let μ : Measure (UnitSphere n) := Measure.map f (@uniformUnitSphereMeasure n)
  have hμ : IsProbabilityMeasure μ := inferInstance
  let := hμ
  have hLaw : HasLaw (fun x : UnitSphere n => x.val) (Coordinates.coordinateUniformLaw n) μ := by
    refine ⟨measurable_subtype_coe.aemeasurable, ?_⟩
    change Measure.map (fun x : UnitSphere n => x.val)
      (Measure.map f (@uniformUnitSphereMeasure n)) = _
    rw [Measure.map_map measurable_subtype_coe hf]
    rfl
  have hInv : Invariant n μ (fun x : UnitSphere n => x.val) :=
    (Coordinates.invariant_iff_hasLaw n hn μ (fun x : UnitSphere n => x.val)
      measurable_subtype_coe (fun x => x.property)).mpr hLaw
  refine ⟨μ, ⟨hμ, hInv⟩, ?_⟩
  intro ν hν
  let := hν.1
  have heq : Measure.map (fun x : UnitSphere n => x.val) ν =
      Measure.map (fun x : UnitSphere n => x.val) μ :=
    invariant_realizations_same_law n hn (UnitSphere n) ν (fun x => x.val)
      measurable_subtype_coe (fun x => x.property) hν.2
      (UnitSphere n) μ (fun x => x.val) measurable_subtype_coe (fun x => x.property) hInv
  have hclosed : IsClosed {x : Vec n | Unit n x} := by
    unfold Unit
    exact isClosed_eq (by fun_prop) continuous_const
  exact (MeasurableEmbedding.subtype_coe hclosed.measurableSet).map_injective heq


/-- The full uniqueness interface, with no auxiliary proposition alias in its type. -/
theorem invariant_realizations_same_law_explicit :
    ∀ n : ℕ, 0 < n →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → Vec n), Measurable X → (∀ ω, Unit n (X ω)) → Invariant n μ X →
      ∀ (Ω' : Type v) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (Y : Ω' → Vec n), Measurable Y → (∀ ω, Unit n (Y ω)) → Invariant n ν Y →
        Measure.map X μ = Measure.map Y ν :=
  invariant_realizations_same_law

/-- Existence and uniqueness directly on the coordinate unit-vector subtype. -/
theorem unique_invariant_unit_probability_explicit :
    ∀ n : ℕ, 0 < n →
      ∃! μ : Measure {x : Vec n // Unit n x},
        IsProbabilityMeasure μ ∧ Invariant n μ (fun x => x.val) :=
  unique_invariant_unit_probability

end NumStability.HDP.Metric.Sphere.IntrinsicCoordinates
