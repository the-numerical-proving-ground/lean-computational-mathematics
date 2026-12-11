import ComputationalMathematics.HDP.Metric.Sphere.PolarizationLaw
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.MulAction
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Radial scaling of spherical neighborhoods and area

Positive radial homeomorphisms transport actual-witness neighborhoods exactly,
including negative radii and arbitrary outer-area sets. Coordinate and ambient
pushforwards agree with the established spherical-vector law; the empty
dimension-zero unit sphere retains its zero measure.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.RadialScaling
open Set _root_.NumStability.HDP.Metric MeasureTheory
open scoped InnerProductSpace NNReal
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw

section Carrier
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] theorem radiusScale_val (R : ℝ) (hR : 0 < R) (x : RadiusSphere E 1) :
    (radiusScale R hR x).val = R • x.val := rfl

@[simp] theorem radiusScale_symm_val (R : ℝ) (hR : 0 < R) (y : RadiusSphere E R) :
    ((radiusScale R hR).symm y).val = R⁻¹ • y.val := rfl

/-- The actual subtype metric scales by the positive radius R. -/
theorem radiusScale_dist (R : ℝ) (hR : 0 < R) (x y : RadiusSphere E 1) :
    dist (radiusScale R hR x) (radiusScale R hR y) = R * dist x y := by
  change dist (R • x.val) (R • y.val) = R * dist x.val y.val
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hR]

/-- Exact preimage identity for literal existential closed-radius neighborhoods.
Every real t is allowed. No closure, compactness or approximate witness enters. -/
theorem radiusScale_preimage_witnessedNeighborhood (R : ℝ) (hR : 0 < R)
    (A : Set (RadiusSphere E R)) (t : ℝ) :
    (radiusScale R hR) ⁻¹' closedRadiusNeighborhood A t =
      closedRadiusNeighborhood ((radiusScale R hR) ⁻¹' A) (t / R) := by
  let e := radiusScale (E := E) R hR
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · change e (e.symm y) ∈ A
      simpa only [e.apply_symm_apply] using hy
    · have hscale : dist (e x) y = R * dist x (e.symm y) := by
        have hdist : dist (e x) (e (e.symm y)) = R * dist x (e.symm y) :=
          radiusScale_dist R hR x (e.symm y)
        simpa only [e.apply_symm_apply] using hdist
      rw [hscale] at hxy
      exact (le_div_iff₀ hR).2 (by simpa only [mul_comm] using hxy)
  · rintro ⟨y, hy, hxy⟩
    refine ⟨e y, hy, ?_⟩
    rw [radiusScale_dist]
    exact (by simpa only [mul_comm] using (le_div_iff₀ hR).1 hxy)

/-- The corresponding image identity, retaining actual witnesses in both
spheres. The unit radius is t/R and the scaled radius is t. -/
theorem radiusScale_image_witnessedNeighborhood (R : ℝ) (hR : 0 < R)
    (B : Set (RadiusSphere E 1)) (t : ℝ) :
    radiusScale R hR '' closedRadiusNeighborhood B (t / R) =
      closedRadiusNeighborhood (radiusScale R hR '' B) t := by
  let e := radiusScale (E := E) R hR
  have hpre : e ⁻¹' closedRadiusNeighborhood (e '' B) t = closedRadiusNeighborhood B (t / R) := by
    rw [radiusScale_preimage_witnessedNeighborhood, preimage_image_eq B e.injective]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (show x ∈ e ⁻¹' closedRadiusNeighborhood (e '' B) t from hpre.symm ▸ hx)
  · intro hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    rw [← hpre]
    change e (e.symm z) ∈ closedRadiusNeighborhood (e '' B) t
    simpa only [e.apply_symm_apply] using hz

end Carrier

section RadiusLaw

theorem area_probability {n : ℕ} (hn : 0 < n) (R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure (area n R hR) := by
  let := unitArea_probability hn
  unfold area
  exact inferInstance

/-- Exact outer-area transport for ALL sets. The measurable embedding API
justifies this without imposing measurability of A. -/
theorem area_apply (n : ℕ) (R : ℝ) (hR : 0 < R)
    (A : Set (RadiusSphere (Euclidean n) R)) :
    area n R hR A =
      unitArea n ((radiusScale R hR) ⁻¹' A) :=
  (radiusScale R hR).measurableEmbedding.map_apply (unitArea n) A

theorem area_image_apply (n : ℕ) (R : ℝ) (hR : 0 < R)
    (B : Set (RadiusSphere (Euclidean n) 1)) :
    area n R hR (radiusScale R hR '' B) = unitArea n B := by
  rw [area_apply, preimage_image_eq B (radiusScale R hR).injective]

/-- Actual neighborhood outer area equals unit-sphere neighborhood outer area
at radius t/R, for every set and every real t. -/
theorem area_witnessedNeighborhood (n : ℕ) (R : ℝ) (hR : 0 < R)
    (A : Set (RadiusSphere (Euclidean n) R)) (t : ℝ) :
    area n R hR (closedRadiusNeighborhood A t) =
      unitArea n
        (closedRadiusNeighborhood ((radiusScale R hR) ⁻¹' A) (t / R)) := by
  rw [area_apply, radiusScale_preimage_witnessedNeighborhood]

/-- A reusable exact carrier bridge for the ambient Euclidean pushforward. -/
theorem area_ambient_map (n : ℕ) (R : ℝ) (hR : 0 < R) :
    Measure.map (fun x : RadiusSphere (Euclidean n) R => x.val) (area n R hR) =
      Measure.map
        (fun x : Metric.sphere (0 : Euclidean n) 1 => R • (x : Euclidean n))
        (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) := by
  unfold area unitArea
  rw [Measure.map_map measurable_subtype_coe (radiusScale R hR).continuous.measurable,
    Measure.map_map (measurable_subtype_coe.comp (radiusScale R hR).continuous.measurable)
      (metricToNormSphere n).continuous.measurable]
  rfl

/-- The actual published coordinate convention is WithLp.ofLp, not an
unproved identification of normed Euclidean and raw Pi carriers. -/
def radiusSphereCoordinates (n : ℕ) (R : ℝ) :
    RadiusSphere (Euclidean n) R → (Fin n → ℝ) := fun x => WithLp.ofLp x.val

theorem continuous_radiusSphereCoordinates (n : ℕ) (R : ℝ) :
    Continuous (radiusSphereCoordinates n R) :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val

theorem area_coordinate_map (n : ℕ) (R : ℝ) (hR : 0 < R) :
    Measure.map (radiusSphereCoordinates n R) (area n R hR) =
      Measure.map
        (fun x : Metric.sphere (0 : Euclidean n) 1 => R • WithLp.ofLp (x : Euclidean n))
        (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n) := by
  unfold area unitArea
  rw [Measure.map_map (continuous_radiusSphereCoordinates n R).measurable
      (radiusScale R hR).continuous.measurable,
    Measure.map_map ((continuous_radiusSphereCoordinates n R).measurable.comp
      (radiusScale R hR).continuous.measurable) (metricToNormSphere n).continuous.measurable]
  rfl

theorem sqrt_dimension_pos {n : ℕ} (hn : 0 < n) : 0 < Real.sqrt (n : ℝ) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 hn)

/-- Exact equality with the already published sphericalVectorMeasure at
R=sqrt(n), on its actual raw-coordinate carrier. Valid also for n=1. -/
theorem sqrtDimensionArea_coordinate_map {n : ℕ} (hn : 0 < n) :
    Measure.map (radiusSphereCoordinates n (Real.sqrt n))
      (area n (Real.sqrt n) (sqrt_dimension_pos hn)) =
        NumStability.HDP.Vector.Spherical.sphericalVectorMeasure n := by
  rw [area_coordinate_map]
  rfl

/-- The corresponding ambient equality is the raw-coordinate published law
pushed through the actual WithLp.toLp inverse carrier map. -/
theorem sqrtDimensionArea_ambient_map {n : ℕ} (hn : 0 < n) :
    Measure.map (fun x : RadiusSphere (Euclidean n) (Real.sqrt n) => x.val)
      (area n (Real.sqrt n) (sqrt_dimension_pos hn)) =
        Measure.map (WithLp.toLp 2)
          (NumStability.HDP.Vector.Spherical.sphericalVectorMeasure n) := by
  rw [← sqrtDimensionArea_coordinate_map hn,
    Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable
      (continuous_radiusSphereCoordinates n (Real.sqrt n)).measurable]
  rfl

end RadiusLaw

section DimensionZero

/-- The actual dimension-zero unit sphere is empty. The radius-zero singleton
is a different carrier and is not substituted for it in normalization. -/
theorem zero_dimension_unit_sphere_isEmpty : IsEmpty (RadiusSphere (Euclidean 0) 1) := by
  constructor
  intro x
  have hx : x.val = 0 := Subsingleton.elim _ _
  have hbad : (0 : ℝ) = 1 := by simpa only [hx, norm_zero] using x.property
  exact zero_ne_one hbad

theorem unitArea_zero_dimension : unitArea 0 = 0 := by
  let := zero_dimension_unit_sphere_isEmpty
  exact Measure.eq_zero_of_isEmpty _

theorem area_zero_dimension (R : ℝ) (hR : 0 < R) :
    area 0 R hR = 0 := by
  rw [area, unitArea_zero_dimension, Measure.map_zero]

/-- The published n=0 spherical vector measure is also zero, since its source
unit-sphere carrier is empty. No probability assertion is made for this case. -/
theorem sphericalVectorMeasure_zero_dimension :
    NumStability.HDP.Vector.Spherical.sphericalVectorMeasure 0 = 0 := by
  let := zero_dimension_unit_sphere_isEmpty
  let : IsEmpty (Metric.sphere (0 : Euclidean 0) 1) :=
    ⟨fun x => isEmptyElim (metricToNormSphere 0 x)⟩
  have hμ : (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure 0) = 0 :=
    Measure.eq_zero_of_isEmpty _
  rw [NumStability.HDP.Vector.Spherical.sphericalVectorMeasure, hμ, Measure.map_zero]

end DimensionZero
end NumStability.HDP.Metric.Sphere.RadialScaling
