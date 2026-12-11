import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Area
import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Chord
import ComputationalMathematics.HDP.Metric.Sphere.Defs

/-!
# Canonical radius-sphere area in stereographic coordinates

Actual canonical sphere probability is expressed through finite positive Haar-weighted coordinate mass. Dilation and normalization are proved before evaluation of literal chart images.
-/

noncomputable section

namespace NumStability.HDP.Metric.Sphere.Stereographic
open MeasureTheory ProbabilityTheory _root_.NumStability.HDP.Metric Set Filter Module
open scoped ENNReal Topology InnerProductSpace
open NumStability.Geometry.Sphere.Stereographic NumStability.Geometry.Sphere.Stereographic
open NumStability.Geometry.Sphere.Stereographic

variable {n k : ℕ} (p : EuclideanSpace ℝ (Fin n))
/-- The Borel σ-algebra on the orthogonal complement `(ℝ ∙ p)ᗮ`. -/
local instance orthogonalComplementMeasurableSpace : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
local instance : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩

/-- True Haar measure weighted by the explicit scaled chart Gram factor. -/
def weightedCoordinates (k : ℕ) (R : ℝ) : Measure (ℝ ∙ p)ᗮ :=
  (perpendicularVolume p).withDensity
    (fun w => ENNReal.ofReal (scaledFactor p R w ^ k))

/-- The actual public positive-radius carrier chart, including its literal
radial scaling and metric-to-norm sphere identification. -/
def scaledSphereChart (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R) :
    (ℝ ∙ p)ᗮ → NumStability.HDP.Metric.Sphere.RadiusSphere
      (EuclideanSpace ℝ (Fin n)) R :=
  fun w => NumStability.HDP.Metric.Sphere.radiusScale R hR
    (NumStability.HDP.Metric.Sphere.metricToNormSphere n
      (stereoInvFun hp (R⁻¹ • w)))

theorem scaledSphereChart_val (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (w : (ℝ ∙ p)ᗮ) :
    (scaledSphereChart p hp R hR w : EuclideanSpace ℝ (Fin n)) =
      scaledInverseChart p hp R w := rfl

theorem scaledSphereChart_measurableEmbedding (hp : ‖p‖ = 1)
    (R : ℝ) (hR : 0 < R) : MeasurableEmbedding (scaledSphereChart p hp R hR) := by
  let d := (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')) :
    (ℝ ∙ p)ᗮ ≃ₜ (ℝ ∙ p)ᗮ)
  let g := (NumStability.HDP.Metric.Sphere.metricToNormSphere n).trans
    (NumStability.HDP.Metric.Sphere.radiusScale R hR)
  exact g.measurableEmbedding.comp
    ((sphere_chart_measurableEmbedding p hp).comp d.measurableEmbedding)

set_option backward.isDefEq.respectTransparency false in
/-- The full weighted-coordinate measure dilation, from the actual Haar
scaling theorem. Both densities remain operative. -/
theorem map_dilate_weightedCoordinates (R : ℝ) (hR : 0 < R)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) :
    Measure.map (fun w : (ℝ ∙ p)ᗮ => R⁻¹ • w) (weightedCoordinates p k R) =
      ENNReal.ofReal (R ^ k) • ((perpendicularVolume p).withDensity
        (fun w => ENNReal.ofReal (chartDensity k w))) := by
  let : (perpendicularVolume p).IsAddHaarMeasure := by
    dsimp only [perpendicularVolume]
    infer_instance
  have hd : finrank ℝ (ℝ ∙ p)ᗮ = k := by
    simpa using Module.finrank_eq_card_basis b.toBasis
  have hq : Measurable (fun w : (ℝ ∙ p)ᗮ => ENNReal.ofReal (chartDensity k w)) :=
    (chartDensity_continuous k).measurable.ennreal_ofReal
  have hD : Measurable (fun w : (ℝ ∙ p)ᗮ => R⁻¹ • w) := by fun_prop
  have hmap : Measure.map (fun w : (ℝ ∙ p)ᗮ => R⁻¹ • w) (perpendicularVolume p) =
      ENNReal.ofReal (R ^ k) • perpendicularVolume p := by
    rw [Measure.map_addHaar_smul (perpendicularVolume p) (inv_ne_zero hR.ne'), hd]
    congr 1
    simp only [inv_pow, inv_inv, abs_of_pos (pow_pos hR k)]
  ext A hA
  rw [Measure.map_apply hD hA, weightedCoordinates,
    withDensity_apply _ (hD hA)]
  have hf : (fun w : (ℝ ∙ p)ᗮ => ENNReal.ofReal (scaledFactor p R w ^ k)) =
      fun w => ENNReal.ofReal (chartDensity k (R⁻¹ • w)) := by
    funext w
    rw [chartDensity, chartFactor_scaled p R hR]
  rw [hf, ← setLIntegral_map hA hq hD, hmap, setLIntegral_smul_measure,
    smul_apply, withDensity_apply _ hA]

/-- Before normalization the exact scaled chart pushforward is R^k times
actual radius-scaled cone area. -/
theorem map_scaledSphereChart_weighted (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ (EuclideanSpace ℝ (Fin n)))
    (hk : 1 ≤ k) :
    Measure.map (scaledSphereChart p hp R hR) (weightedCoordinates p k R) =
      ENNReal.ofReal (R ^ k) • Measure.map
        ((NumStability.HDP.Metric.Sphere.metricToNormSphere n).trans
          (NumStability.HDP.Metric.Sphere.radiusScale R hR))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let g := (NumStability.HDP.Metric.Sphere.metricToNormSphere n).trans
    (NumStability.HDP.Metric.Sphere.radiusScale R hR)
  have hD : Measurable (fun w : (ℝ ∙ p)ᗮ => R⁻¹ • w) := by fun_prop
  have hf := (sphere_chart_measurableEmbedding p hp).measurable
  have hg := g.measurable
  change Measure.map ((g ∘ stereoInvFun hp) ∘ (fun w : (ℝ ∙ p)ᗮ => R⁻¹ • w)) _ = _
  rw [← Measure.map_map (hg.comp hf) hD,
    map_dilate_weightedCoordinates p R hR b, Measure.map_smul _ (hg.comp hf).aemeasurable,
    ← Measure.map_map hg hf]
  change ENNReal.ofReal (R ^ k) • Measure.map g (chartArea p k hp) = _
  rw [chartArea_eq_toSphere p hp b c hk]

/-- A common explicit factor; no event A occurs in this definition. -/
def areaFactor (k : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ)⁻¹ *
    (ENNReal.ofReal (R ^ k))⁻¹

/-- Equality of complete Borel measures, derived before event evaluation. -/
theorem area_eq_scaled_chart_measure (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ (EuclideanSpace ℝ (Fin n)))
    (hk : 1 ≤ k) :
    NumStability.HDP.Metric.Sphere.area n R hR =
      areaFactor (n := n) k R • Measure.map (scaledSphereChart p hp R hR)
        (weightedCoordinates p k R) := by
  rw [map_scaledSphereChart_weighted p hp R hR b c hk, smul_smul, areaFactor]
  rw [mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
  simp only [NumStability.HDP.Metric.Sphere.area,
    NumStability.HDP.Metric.Sphere.unitArea,
    NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure, ProbabilityTheory.cond,
    Measure.restrict_univ]
  rw [Measure.map_map (NumStability.HDP.Metric.Sphere.radiusScale R hR).measurable
    (NumStability.HDP.Metric.Sphere.metricToNormSphere n).measurable,
    Measure.map_smul _ ((NumStability.HDP.Metric.Sphere.radiusScale R hR).measurable.comp
      (NumStability.HDP.Metric.Sphere.metricToNormSphere n).measurable).aemeasurable]
  rfl

/-- Compact/Borel coordinate image formula. The actual embedding is used,
so no arbitrary-set map equality follows just from mere measurability. -/
theorem area_scaledSphereChart_image (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ (EuclideanSpace ℝ (Fin n)))
    (hk : 1 ≤ k) (A : Set (ℝ ∙ p)ᗮ) (hA : MeasurableSet A) :
    NumStability.HDP.Metric.Sphere.area n R hR (scaledSphereChart p hp R hR '' A) =
      areaFactor (n := n) k R * ∫⁻ w in A,
        ENNReal.ofReal (scaledFactor p R w ^ k) ∂perpendicularVolume p := by
  rw [area_eq_scaled_chart_measure p hp R hR b c hk, smul_apply,
    (scaledSphereChart_measurableEmbedding p hp R hR).map_apply,
    Set.preimage_image_eq A (scaledSphereChart_measurableEmbedding p hp R hR).injective,
    weightedCoordinates, withDensity_apply _ hA]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Finiteness and positivity of the common factor follow from the existing
positive finite sphere Haar/cone mass, not a normalization assumption. -/
theorem areaFactor_pos_lt_top (R : ℝ) (hR : 0 < R)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ (EuclideanSpace ℝ (Fin n)))
    (hp : ‖p‖ = 1) (hk : 1 ≤ k) :
    0 < areaFactor (n := n) k R ∧ areaFactor (n := n) k R < ∞ := by
  let : (perpendicularVolume p).IsAddHaarMeasure := by
    dsimp only [perpendicularVolume]
    infer_instance
  have hd : finrank ℝ (ℝ ∙ p)ᗮ = k := by
    simpa using Module.finrank_eq_card_basis b.toBasis
  have hm := chartDensity_lintegral_pos_lt_top (μ := perpendicularVolume p) k hd hk
  have he : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ∫⁻ w : (ℝ ∙ p)ᗮ, ENNReal.ofReal (chartDensity k w) ∂perpendicularVolume p := by
    rw [← chartArea_eq_toSphere p hp b c hk, chartArea,
      (sphere_chart_measurableEmbedding p hp).map_apply, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
  unfold areaFactor
  rw [he]
  constructor
  · exact ENNReal.mul_pos_iff.2
      ⟨ENNReal.inv_pos.mpr hm.2.ne, ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top⟩
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hm.1)
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hR k)))

set_option backward.isDefEq.respectTransparency false in
/-- Exact true tangent-Haar to ordinary Euclidean-coordinate weighted law.
The basis map is the existing actual linear isometry, not a law oracle. -/
theorem map_frame_weightedCoordinates (R : ℝ)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) :
    Measure.map b.repr (weightedCoordinates p k R) =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).withDensity
        (fun z => ENNReal.ofReal ((4 * R ^ 2 / (‖z‖ ^ 2 + 4 * R ^ 2)) ^ k)) := by
  have hf : Measurable (fun z : EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal ((4 * R ^ 2 / (‖z‖ ^ 2 + 4 * R ^ 2)) ^ k)) := by fun_prop
  have hb := b.repr.continuous.measurable
  have hm := actual_frame_measurePreserving p b
  ext B hB
  rw [Measure.map_apply hb hB, weightedCoordinates, withDensity_apply _ (hb hB)]
  calc
    _ = ∫⁻ w in b.repr ⁻¹' B, ENNReal.ofReal
        ((4 * R ^ 2 / (‖b.repr w‖ ^ 2 + 4 * R ^ 2)) ^ k) ∂perpendicularVolume p := by
      apply setLIntegral_congr_fun (hb hB)
      intro w hw
      simp only [scaledFactor, b.repr.norm_map]
    _ = ∫⁻ z in B, ENNReal.ofReal
        ((4 * R ^ 2 / (‖z‖ ^ 2 + 4 * R ^ 2)) ^ k)
          ∂Measure.map b.repr (perpendicularVolume p) :=
      (setLIntegral_map hB hf hb).symm
    _ = _ := by rw [hm.map_eq, withDensity_apply _ hB]

end NumStability.HDP.Metric.Sphere.Stereographic
