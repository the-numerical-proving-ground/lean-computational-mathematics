import ComputationalMathematics.HDP.Geometry.Grassmannian.Coordinates.Objects
import ComputationalMathematics.HDP.Geometry.Grassmannian.SpecialOrthogonalOrbit

/-! Source-independent raw-projector probability. The law is the actual full
orthogonal Haar orbit of a diagonal rank-k projector. No concentration statement
or profile is used in the law characterization below. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Geometry.Grassmannian.Coordinates.Canonical
open NumStability.RealProjection NumStability.EuclideanProjection

/-- Literal diagonal rank-k reference matrix. -/
def diagonal (n k : ℕ) (hk : k ≤ n) : Mat n :=
  coordinateProjectionMatrix (firstCoordinates n k hk)

/-- A raw projector sampled by the actual forward O(n) conjugation orbit. -/
def sample (n k : ℕ) (hk : k ≤ n) (U : NumStability.RealOrthogonalGroup n) :
    Grassmannian n k :=
  ⟨conjugatedCoordinateProjectionMatrix (firstCoordinates n k hk) U⁻¹,
    (projector_iff n k _).mpr ⟨conjugatedCoordinateProjectionMatrix_transpose _ _,
      conjugatedCoordinateProjectionMatrix_sq _ _, by
        rw [conjugatedCoordinateProjectionMatrix_trace, firstCoordinates_card]⟩⟩

/-- The sampled matrix is precisely Q diag(I_k,0) Q-transpose. -/
theorem sample_val (n k : ℕ) (hk : k ≤ n) (U : NumStability.RealOrthogonalGroup n) :
    (sample n k hk U).val = Conjugate n U (diagonal n k hk) := by
  change (U : Matrix (Fin n) (Fin n) ℝ).transpose.transpose *
    coordinateProjectionMatrix (firstCoordinates n k hk) *
    (U : Matrix (Fin n) (Fin n) ℝ).transpose = _
  rw [Matrix.transpose_transpose]
  rfl

lemma measurable_sample (n k : ℕ) (hk : k ≤ n) : Measurable (sample n k hk) := by
  apply measurable_comap_iff.mpr
  rw [← BorelSpace.measurable_eq]
  exact (continuous_conjugatedCoordinateProjectionMatrix (firstCoordinates n k hk)).measurable.comp
    (show Measurable (Inv.inv : NumStability.RealOrthogonalGroup n → _) from continuous_inv.measurable)

/-- Canonical full law on the raw symmetric/idempotent/trace-k carrier. -/
def law (n k : ℕ) (hk : k ≤ n) : Measure (Grassmannian n k) :=
  (NumStability.normalizedOrthogonalHaar n).map (sample n k hk)
instance law_probability (n k : ℕ) (hk : k ≤ n) : IsProbabilityMeasure (law n k hk) := by
  unfold law; infer_instance

lemma measurable_val (n k : ℕ) : Measurable (Subtype.val : Grassmannian n k → Mat n) := by
  change @Measurable _ _ ((borel (Mat n)).comap Subtype.val) _ Subtype.val
  rw [← BorelSpace.measurable_eq]
  exact comap_measurable Subtype.val

/-- The complete matrix law is literally the forward conjugation Haar pushforward. -/
theorem law_map_val_eq_forward_orbit (n k : ℕ) (hk : k ≤ n) :
    (law n k hk).map Subtype.val = (NumStability.normalizedOrthogonalHaar n).map
      (fun U : NumStability.RealOrthogonalGroup n => Conjugate n U (diagonal n k hk)) := by
  rw [law, Measure.map_map (measurable_val n k) (measurable_sample n k hk)]
  congr 1

/-- Forward and inverse conventions have the same full law because actual O(n)
Haar probability is inversion invariant. -/
theorem law_map_val_eq_haar (n k : ℕ) (hk : k ≤ n) :
    (law n k hk).map Subtype.val = NumStability.HDP.Matrix.Projection.haarProjectionLaw
      (firstCoordinates n k hk) := by
  rw [law, Measure.map_map (measurable_val n k) (measurable_sample n k hk)]
  change (NumStability.normalizedOrthogonalHaar n).map
    (conjugatedCoordinateProjectionMatrix (firstCoordinates n k hk) ∘ Inv.inv) = _
  rw [← Measure.map_map (continuous_conjugatedCoordinateProjectionMatrix _).measurable
    continuous_inv.measurable, NumStability.normalizedOrthogonalHaar_map_inv]
  rfl

/-- All Borel events, every orthogonal map, arbitrary prescribed probability
realizations. The conclusion is the entire raw-carrier law, including both rank
endpoints and dimension1. No concentration premise is involved. -/
theorem invariant_iff_hasLaw {Ω : Type u} [MeasurableSpace Ω]
    (n k : ℕ) (hk : k ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Grassmannian n k) (hX : Measurable X) :
    Invariant n k μ X ↔ HasLaw X (law n k hk) μ := by
  rw [invariant_iff_matrix_hasLaw n k hk μ X hX]
  constructor
  · intro h
    refine ⟨hX.aemeasurable, ?_⟩
    apply NumStability.HDP.RealSubspace.CanonicalLaw.measure_eq_of_comap
      (Subtype.val : Grassmannian n k → Mat n) (by
        change (borel (Mat n)).comap Subtype.val = _
        rw [← BorelSpace.measurable_eq])
    rw [Measure.map_map (measurable_val n k) hX, law_map_val_eq_haar]
    exact h.map_eq
  · intro h
    have hval : HasLaw (Subtype.val : Grassmannian n k → Mat n)
        (NumStability.HDP.Matrix.Projection.haarProjectionLaw (firstCoordinates n k hk))
        (law n k hk) := ⟨(measurable_val n k).aemeasurable, law_map_val_eq_haar n k hk⟩
    exact hval.comp h

/-- The entire raw law exists and itself satisfies the recalled event predicate. -/
theorem law_invariant (n k : ℕ) (hk : k ≤ n) :
    Invariant n k (law n k hk) (id : Grassmannian n k → Grassmannian n k) :=
  (invariant_iff_hasLaw n k hk (law n k hk) id measurable_id).mpr
    ⟨measurable_id.aemeasurable, Measure.map_id⟩

end NumStability.HDP.Geometry.Grassmannian.Coordinates.Canonical
