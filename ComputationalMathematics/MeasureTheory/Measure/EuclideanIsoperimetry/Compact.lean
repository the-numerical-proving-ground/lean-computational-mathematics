import ComputationalMathematics.HDP.Metric.Sphere.Stereographic.Neighborhood
import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.WeightedMass
import ComputationalMathematics.MeasureTheory.Measure.Lebesgue.EuclideanBall
import ComputationalMathematics.HDP.Metric.Sphere.CapComparison

/-!
# Compact Euclidean isoperimetry from sphere caps

The unconditional sphere cap comparison, actual weighted chart law and witnessed-neighborhood transport prove the compact strict-ball bound. Only ball masses pass to the endpoint limit; no neighborhood continuity or Euclidean isoperimetric premise is used.
-/

noncomputable section

namespace NumStability.MeasureTheory.EuclideanIsoperimetry
open _root_.MeasureTheory Metric Set Filter Module
open scoped Topology ENNReal InnerProductSpace
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open NumStability.Geometry.Sphere.Stereographic
open NumStability.Geometry.Sphere.Stereographic
open NumStability.HDP.Metric.Sphere.Stereographic
open NumStability.Geometry.Sphere.Stereographic
open NumStability.HDP.Metric.Sphere.Stereographic

variable {n k : ℕ} (p : EuclideanSpace ℝ (Fin n))
/-- The Borel σ-algebra on the orthogonal complement `(ℝ ∙ p)ᗮ`. -/
local instance orthogonalComplementMeasurableSpace : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
local instance : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Exact normalized-coordinate ball mass calibration, using the actual
orthonormal basis transport already proved for true perpendicular Haar. -/
theorem perpendicular_ball_mass (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) (r : ℝ) :
    perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) r) =
      (volume : Measure (EuclideanSpace ℝ (Fin k))) (closedBall 0 r) := by
  have hm := actual_frame_measurePreserving p b
  have he := hm.measure_preimage
    (s := closedBall (0 : EuclideanSpace ℝ (Fin k)) r)
    isClosed_closedBall.measurableSet.nullMeasurableSet
  have hpre : b.repr ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin k)) r =
      closedBall (0 : (ℝ ∙ p)ᗮ) r := by
    simpa only [map_zero] using b.repr.preimage_closedBall (0 : EuclideanSpace ℝ (Fin k)) r
  rw [hpre] at he
  exact he

theorem perpendicular_unit_ball_positive_finite
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) :
    0 < perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) 1) ∧
      perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) 1) < ∞ := by
  rw [perpendicular_ball_mass p b 1]
  exact ⟨Metric.measure_closedBall_pos volume 0 (by norm_num),
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).measure_lt_top⟩

set_option backward.isDefEq.respectTransparency false in
/-- This specializes Mathlib's actual Haar ball polynomial to the existing
perpendicular measure; it introduces no new Euclidean volume normalization. -/
theorem perpendicular_ball_polynomial
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) {r : ℝ} (hr : 0 ≤ r) :
    perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) r) =
      ENNReal.ofReal (r ^ k) * perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) 1) := by
  let : (perpendicularVolume p).IsAddHaarMeasure := by
    dsimp only [perpendicularVolume]
    infer_instance
  have hd : finrank ℝ (ℝ ∙ p)ᗮ = k := by simpa using Module.finrank_eq_card_basis b.toBasis
  rw [Measure.addHaar_closedBall' (perpendicularVolume p) (0 : (ℝ ∙ p)ᗮ) hr, hd]

/-- Only reference-ball volumes enter this limit. The fixed neighborhood on
the other side may have arbitrary outer measure. -/
theorem tendsto_perpendicular_ball_mass
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ) {f : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun j => perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) (f j))) atTop
      (𝓝 (perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) r))) := by
  have hpos : ∀ᶠ j in atTop, 0 < f j := hf.eventually (Ioi_mem_nhds hr)
  have hc := ENNReal.tendsto_ofReal (hf.pow k)
  have hu : perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) 1) ≠ ∞ :=
    (perpendicular_unit_ball_positive_finite p b).2.ne
  have hlim := ENNReal.Tendsto.mul_const hc (Or.inr hu)
  rw [perpendicular_ball_polynomial p b hr.le]
  exact hlim.congr' (hpos.mono fun j hj => (perpendicular_ball_polynomial p b hj.le).symm)

theorem scaledSphereChart_continuous (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R) :
    Continuous (scaledSphereChart p hp R hR) := by
  exact (radiusScale R hR).continuous.comp
    ((metricToNormSphere n).continuous.comp
      ((continuous_stereoInvFun hp).comp (by fun_prop)))

/-- The checked ambient cap image is exactly the literal cap used by the
public unconditional spherical comparison theorem. -/
theorem scaledSphereChart_ball_eq_lowerCap (hp : ‖p‖ = 1)
    (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 0 ≤ s) :
    scaledSphereChart p hp R hR '' closedBall (0 : (ℝ ∙ p)ᗮ) s =
      CapComparison.lowerCap n R p (R * (s ^ 2 - 4 * R ^ 2) / (s ^ 2 + 4 * R ^ 2)) := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    change inner ℝ p (scaledInverseChart p hp R w) ≤ _
    apply (scaledInverseChart_cap_iff p hp R hR s hs w).2
    rw [mem_closedBall] at hw
    change dist (w : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)) ≤ s at hw
    rwa [dist_zero_right] at hw
  · intro hx
    have hraw : (x : EuclideanSpace ℝ (Fin n)) ∈
        scaledInverseChart p hp R '' closedBall (0 : (ℝ ∙ p)ᗮ) s := by
      rw [scaledInverseChart_image_closedBall p hp R hR s hs]
      exact ⟨x.property, hx⟩
    rcases hraw with ⟨w, hw, he⟩
    exact ⟨w, hw, Subtype.ext he⟩

/-- For every fixed 0<u<t, the right-hand neighborhood is N_t(K) throughout
both the actual spherical comparison and the radius-to-infinity limit. -/
theorem compact_strict_ball_below_radius
    (hn : 0 < n) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ (EuclideanSpace ℝ (Fin n))) (hk : 1 ≤ k)
    (K : Set (ℝ ∙ p)ᗮ) (hK : IsCompact K)
    (s : ℝ) (hs : 0 < s)
    (hstrict : perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) s) < perpendicularVolume p K)
    (t u : ℝ) (hu : 0 < u) (hut : u < t) :
    perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) (s + u)) ≤
      perpendicularVolume p (closedRadiusNeighborhood K t) := by
  obtain ⟨M, hM, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hη : 0 < t - u := sub_pos.mpr hut
  obtain ⟨R₀, hR₀, htransfer⟩ := eventual_neighborhood_transfer p hp M hM.le u hu (t - u) hη
  have hlimitK := tendsto_weightedMass_isCompact p (perpendicularVolume p) k K hK
  have hlimitB := tendsto_weightedMass_isCompact p (perpendicularVolume p) k
    (closedBall (0 : (ℝ ∙ p)ᗮ) s) (isCompact_closedBall _ _)
  have hstrictR := hlimitB.eventually_lt hlimitK hstrict
  have hlimitLarge := tendsto_weightedMass_isCompact p (perpendicularVolume p) k
    (closedBall (0 : (ℝ ∙ p)ᗮ) (s + u)) (isCompact_closedBall _ _)
  have hNt : MeasurableSet (closedRadiusNeighborhood K t) := by
    rw [closedRadiusNeighborhood_eq_cthickening_of_isCompact hK (by linarith : 0 ≤ t)]
    exact isClosed_cthickening.measurableSet
  have hpne : p ≠ 0 := by
    intro he
    rw [he, norm_zero] at hp
    norm_num at hp
  apply le_of_tendsto hlimitLarge
  filter_upwards [hstrictR, eventually_ge_atTop R₀, eventually_gt_atTop (0 : ℝ)]
    with R hmass hlarge hR
  have ha := areaFactor_pos_lt_top p R hR b c hp hk
  have hmassSphere : area n R hR
      (scaledSphereChart p hp R hR '' closedBall (0 : (ℝ ∙ p)ᗮ) s) <
      area n R hR (scaledSphereChart p hp R hR '' K) := by
    rw [area_scaledSphereChart_image p hp R hR b c hk _ isClosed_closedBall.measurableSet,
      area_scaledSphereChart_image p hp R hR b c hk K hK.measurableSet]
    exact (ENNReal.mul_lt_mul_iff_right ha.1.ne' ha.2.ne).mpr hmass
  let β := R * (s ^ 2 - 4 * R ^ 2) / (s ^ 2 + 4 * R ^ 2)
  have hcap : scaledSphereChart p hp R hR '' closedBall (0 : (ℝ ∙ p)ᗮ) s =
      CapComparison.lowerCap n R p β := scaledSphereChart_ball_eq_lowerCap p hp R hR s hs.le
  have hspherical := CapComparison.radius_cap_neighborhood_comparison_of_mass_lt
    n hn R hR p hpne (scaledSphereChart p hp R hR '' K)
    (hK.image (scaledSphereChart_continuous p hp R hR)) β (by rw [← hcap]; exact hmassSphere) u
  have hleft := image_closedBall_add_subset_neighborhood p hp R hR s hs.le u hu.le
  have hright := htransfer R hR hlarge K hbound
  have he : u + (t - u) = t := by ring
  rw [he] at hright
  have hchain : area n R hR
      (scaledSphereChart p hp R hR '' closedBall (0 : (ℝ ∙ p)ᗮ) (s + u)) ≤
      area n R hR (scaledSphereChart p hp R hR '' closedRadiusNeighborhood K t) := by
    calc
      _ ≤ area n R hR (closedRadiusNeighborhood
          (scaledSphereChart p hp R hR '' closedBall (0 : (ℝ ∙ p)ᗮ) s) u) := measure_mono hleft
      _ ≤ area n R hR (closedRadiusNeighborhood (scaledSphereChart p hp R hR '' K) u) := by
        rwa [hcap]
      _ ≤ _ := measure_mono hright
  rw [area_scaledSphereChart_image p hp R hR b c hk _ isClosed_closedBall.measurableSet,
    area_scaledSphereChart_image p hp R hR b c hk _ hNt] at hchain
  have hweight := (ENNReal.mul_le_mul_iff_right ha.1.ne' ha.2.ne).mp hchain
  exact hweight.trans (weightedMass_le_measure p (perpendicularVolume p) k R hR
    (closedRadiusNeighborhood K t))

/-- Unconditional compact strict-ball isoperimetry in actual perpendicular
Euclidean coordinates. Only ball-polynomial continuity is used as u increases
to t; the right-hand neighborhood measure is never varied. -/
theorem compact_strict_ball_comparison
    (hn : 0 < n) (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ (EuclideanSpace ℝ (Fin n))) (hk : 1 ≤ k)
    (K : Set (ℝ ∙ p)ᗮ) (hK : IsCompact K)
    (s : ℝ) (hs : 0 < s)
    (hstrict : perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) s) < perpendicularVolume p K)
    (t : ℝ) (ht : 0 < t) :
    perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) (s + t)) ≤
      perpendicularVolume p (closedRadiusNeighborhood K t) := by
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos (j : ℕ) : 0 < δ j := by dsimp only [δ]; positivity
  have hsmall : ∀ᶠ j in atTop, δ j < t := hδ.eventually (Iio_mem_nhds ht)
  have hlim : Tendsto (fun j => perpendicularVolume p
      (closedBall (0 : (ℝ ∙ p)ᗮ) (s + (t - δ j)))) atTop
      (𝓝 (perpendicularVolume p (closedBall (0 : (ℝ ∙ p)ᗮ) (s + t)))) := by
    apply tendsto_perpendicular_ball_mass p b (add_pos hs ht)
    simpa only [sub_zero] using tendsto_const_nhds.add (tendsto_const_nhds.sub hδ)
  apply le_of_tendsto hlim
  filter_upwards [hsmall] with j hj
  exact compact_strict_ball_below_radius p hn hp b c hk K hK s hs hstrict
    t (t - δ j) (sub_pos.mpr hj) (sub_lt_self _ (hδpos j))

end NumStability.MeasureTheory.EuclideanIsoperimetry
