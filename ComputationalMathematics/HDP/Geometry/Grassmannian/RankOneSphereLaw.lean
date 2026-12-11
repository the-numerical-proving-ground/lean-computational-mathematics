import ComputationalMathematics.HDP.Geometry.Grassmannian.CanonicalProbability
import ComputationalMathematics.HDP.Geometry.Grassmannian.RankOneObservables
import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# The sphere-to-line map and canonical probability

The actual line map is continuous and Borel measurable for the existing
operator-projection topology, and commutes pointwise with orthogonal actions.
In every positive ambient dimension, the full pushforward of the actual
normalized unit-area law equals the canonical ambient and intrinsic Haar laws.
-/

noncomputable section
open MeasureTheory
namespace NumStability.HDP.RealSubspace.RankOneProjective
open NumStability.HDP.RealSubspace
/-- The topology on real subspaces induced by their orthogonal projection operators. -/
local instance (n : ℕ) : TopologicalSpace (Subspace n) := subspaceTopology n
/-- The Borel σ-algebra on real subspaces for the topology of their orthogonal projections. -/
local instance (n : ℕ) : MeasurableSpace (Subspace n) := subspaceBorel n
local instance (n : ℕ) : BorelSpace (Subspace n) := ⟨rfl⟩
/-- The relative Borel σ-algebra on lines through the origin. -/
local instance (n : ℕ) : MeasurableSpace (Grassmannian n 1) := grassmannBorel n 1

/-- Continuity uses the existing operator-induced subspace topology. -/
theorem continuous_toLine_val (n : ℕ) :
    Continuous (fun u : UnitSphere n => (toLine n u).val) := by
  apply continuous_induced_rng.mpr
  exact continuous_projection_toLine n

/-- The relative Grassmannian topology is the actual projection topology. -/
theorem continuous_toLine (n : ℕ) : Continuous (toLine n) := by
  apply continuous_induced_rng.mpr
  exact continuous_toLine_val n

/-- Full ambient projection-Borel measurability, with no a.e. replacement. -/
theorem measurable_toLine_val (n : ℕ) :
    Measurable (fun u : UnitSphere n => (toLine n u).val) :=
  (continuous_toLine_val n).measurable

/-- Full intrinsic projection-Borel measurability. -/
theorem measurable_toLine (n : ℕ) : Measurable (toLine n) :=
  measurable_comap_iff.mpr (measurable_toLine_val n)

/-- Literal orthogonal action on unit vectors. -/
def rotateUnit (n : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (u : UnitSphere n) : UnitSphere n :=
  ⟨NumStability.orthogonalGroupEuclideanLinearIsometryEquiv n U u.val, by
    rw [(NumStability.orthogonalGroupEuclideanLinearIsometryEquiv n U).norm_map,
      u.property]⟩

lemma measurable_rotateUnit (n : ℕ) (U : NumStability.RealOrthogonalGroup n) :
    Measurable (rotateUnit n U) := by
  unfold rotateUnit
  exact ((NumStability.orthogonalGroupEuclideanLinearIsometryEquiv n U).continuous.measurable.comp
    measurable_subtype_coe).subtype_mk

/-- Actual line-map covariance at every unit vector. -/
theorem toLine_rotateUnit (n : ℕ) (U : NumStability.RealOrthogonalGroup n)
    (u : UnitSphere n) :
    (toLine n (rotateUnit n U u)).val = rotateSubspace n U (toLine n u).val := by
  rw [rotateSubspace, toLine_val_eq_span, toLine_val_eq_span, Submodule.map_span,
    Set.image_singleton]
  rfl

/-- Actual normalized cone-area is invariant under the literal orthogonal action. -/
theorem map_unitArea_rotateUnit (n : ℕ) (U : NumStability.RealOrthogonalGroup n) :
    (NumStability.HDP.Metric.Sphere.unitArea n).map (rotateUnit n U) =
      NumStability.HDP.Metric.Sphere.unitArea n := by
  let e := NumStability.orthogonalGroupEuclideanLinearIsometryEquiv n U
  unfold NumStability.HDP.Metric.Sphere.unitArea
  rw [Measure.map_map (measurable_rotateUnit n U)
    (NumStability.HDP.Metric.Sphere.metricToNormSphere n).measurable]
  have hset : Metric.sphere (0 : Euclidean n) 1 = {x : Euclidean n | ‖x‖ = 1} := by
    ext x
    change dist x 0 = 1 ↔ ‖x‖ = 1
    rw [dist_zero_right]
  have key : ∀ {s t : Set (Euclidean n)} (h : s = t) (y : s),
      ((Homeomorph.setCongr h y : t) : Euclidean n) = y := fun _ _ => rfl
  have hv : ∀ y : Metric.sphere (0 : Euclidean n) 1,
      (NumStability.HDP.Metric.Sphere.metricToNormSphere n y).val = y := fun y => key hset y
  have hcomp : rotateUnit n U ∘ NumStability.HDP.Metric.Sphere.metricToNormSphere n =
      NumStability.HDP.Metric.Sphere.metricToNormSphere n ∘
        NumStability.HDP.Vector.Spherical.unitSphereMap e := by
    funext u
    apply Subtype.ext
    refine Eq.trans (b := e (u : Euclidean n)) ?_ rfl
    change e (NumStability.HDP.Metric.Sphere.metricToNormSphere n u).val = e u
    rw [hv]
  rw [hcomp, ← Measure.map_map
    (NumStability.HDP.Metric.Sphere.metricToNormSphere n).measurable
    (NumStability.HDP.Vector.Spherical.measurable_unitSphereMap e),
    NumStability.HDP.Vector.Spherical.map_uniformUnitSphereMeasure_unitSphereMap e]

/-- The complete ambient line-image probability is the actual canonical Haar law. -/
theorem map_unitArea_toLine_ambient (n : ℕ) (hn : 0 < n) :
    (NumStability.HDP.Metric.Sphere.unitArea n).map
        (fun u => (toLine n u).val) = CanonicalLaw.ambientLaw n 1 (by omega) := by
  let : IsProbabilityMeasure
      (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) :=
    NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure_isProbabilityMeasure hn
  let : IsProbabilityMeasure (NumStability.HDP.Metric.Sphere.unitArea n) :=
    Measure.isProbabilityMeasure_map
      (NumStability.HDP.Metric.Sphere.metricToNormSphere n).measurable.aemeasurable
  let : IsProbabilityMeasure ((NumStability.HDP.Metric.Sphere.unitArea n).map
      (fun u => (toLine n u).val)) :=
    inferInstance
  apply CanonicalLaw.ambient_unique n 1 (by omega)
  · intro U
    rw [Measure.map_map (measurable_rotateSubspace n U) (measurable_toLine_val n)]
    have hcomp : rotateSubspace n U ∘ (fun u : UnitSphere n => (toLine n u).val) =
        (fun u : UnitSphere n => (toLine n u).val) ∘ rotateUnit n U := by
      funext u
      exact (toLine_rotateUnit n U u).symm
    rw [hcomp, ← Measure.map_map (measurable_toLine_val n) (measurable_rotateUnit n U),
      map_unitArea_rotateUnit]
  · exact (ae_map_iff (measurable_toLine_val n).aemeasurable
      (CanonicalLaw.measurable_rank_stratum n 1)).mpr
      (Filter.Eventually.of_forall (fun u => (toLine n u).property))

/-- The complete intrinsic pushforward, for every positive ambient dimension. -/
theorem map_unitArea_toLine_intrinsic (n : ℕ) (hn : 0 < n) :
    (NumStability.HDP.Metric.Sphere.unitArea n).map (toLine n) =
      CanonicalLaw.intrinsicLaw n 1 (by omega) := by
  apply CanonicalLaw.intrinsic_unique n 1 (by omega)
  rw [Measure.map_map (CanonicalLaw.measurableEmbedding_val n 1).measurable
    (measurable_toLine n)]
  exact map_unitArea_toLine_ambient n hn

end NumStability.HDP.RealSubspace.RankOneProjective
end
