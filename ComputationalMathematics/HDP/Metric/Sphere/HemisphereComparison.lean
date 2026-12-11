import ComputationalMathematics.HDP.Metric.Sphere.TwoPoint
import ComputationalMathematics.HDP.Metric.Sphere.CapMeasure
import ComputationalMathematics.HDP.Metric.Sphere.Concentration

/-!
# Exact hemisphere comparison for spherical outer area

Every subset of a Euclidean sphere with normalized outer area at least one half
has closed witnessed neighborhoods at least as large as those of the first
coordinate hemisphere, at the same radius. Positive sphere radii, dimension one
and neighborhood radius zero are included.

In dimensions at least two, smaller-radius comparison passes to the exact
radius using rational neighborhoods and the null positive distance levels of a
hemisphere. The two-point canonical law handles dimension one. Radial scaling
transports both the measure and actual distance witnesses without a
measurability premise on the competing set.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Metric
open scoped ENNReal
namespace NumStability.HDP.Metric.Sphere.HemisphereComparison
open NumStability.HDP.Metric.Sphere.TwoPoint

theorem two_point_half_area_hemisphere_comparison
    (A : Set UnitSphereOne) (hA : (1 / 2 : ℝ≥0∞) ≤ sphereLaw A)
    (t : ℝ) (ht : 0 ≤ t) :
    sphereLaw (witnessedNeighborhood hemisphere t) ≤
      sphereLaw (witnessedNeighborhood A t) := by
  by_cases ht2 : t < 2
  · rw [sphereLaw_hemisphere_neighborhood ht, ite_eq_left ht2]
    exact hA.trans (measure_mono (fun x hx => ⟨x, hx, by simpa using ht⟩))
  · have hAnonempty : A.Nonempty := nonempty_of_measure_ne_zero
      (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) hA))
    obtain ⟨y, hy⟩ := hAnonempty
    have hN : witnessedNeighborhood A t = univ := by
      ext x
      simp only [mem_univ, iff_true]
      refine ⟨y, hy, ?_⟩
      have hdiam : dist x y ≤ 2 := by
        rcases unit_sphere_cases x with rfl | rfl <;>
          rcases unit_sphere_cases y with rfl | rfl
        · simp
        · exact dist_plus_minus.le
        · simpa only [dist_comm] using dist_plus_minus.le
        · simp
      exact hdiam.trans (le_of_not_gt ht2)
    rw [hN]
    exact measure_mono (subset_univ _)

open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open scoped InnerProductSpace

theorem arbitrary_half_mass_hemisphere_same_neighborhood_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (A : Set (RadiusSphere (Euclidean n) 1))
    (harea : 1 / 2 ≤ (unitArea n A).toReal) (t : ℝ) (ht : 0 < t) :
    unitArea n (closedRadiusNeighborhood {x | ⟪p, x.val⟫_ℝ ≤ 0} t) ≤
      unitArea n (closedRadiusNeighborhood A t) := by
  let H := CapDistance.closedPoleCap n p 0
  have hmass : (unitArea n H).toReal = 1 / 2 :=
    HalfArea.canonical_lower_hemisphere_mass (by omega) p hp
  have hpos : 0 < unitArea n H := by
    by_contra h
    have hz : unitArea n H = 0 := le_antisymm (le_of_not_gt h) (zero_le)
    rw [hz, ENNReal.toReal_zero] at hmass
    norm_num at hmass
  have hHne : H.Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  let I := {q : ℚ // (q : ℝ) < t}
  let F : I → Set (RadiusSphere (Euclidean n) 1) :=
    fun q => closedRadiusNeighborhood H (q.val : ℝ)
  have hdir : Directed (· ⊆ ·) F := by
    intro i j
    have hk : ((max i.val j.val : ℚ) : ℝ) < t := by
      by_cases h : i.val ≤ j.val
      · simpa only [max_eq_right h] using j.property
      · simpa only [max_eq_left (le_of_not_ge h)] using i.property
    refine ⟨⟨max i.val j.val, hk⟩, ?_, ?_⟩
    · apply closedRadiusNeighborhood_mono_radius
      exact_mod_cast le_max_left i.val j.val
    · apply closedRadiusNeighborhood_mono_radius
      exact_mod_cast le_max_right i.val j.val
  have hunion : (⋃ q : I, F q) = {x | infDist x H < t} := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      obtain ⟨y, hy, hxy⟩ := hq
      exact (infDist_le_dist_of_mem hy).trans_lt (hxy.trans_lt q.property)
    · intro hx
      obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hHne).mp hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
      exact mem_iUnion.mpr ⟨⟨q, hq2⟩, y, hy, hq1.le⟩
  have hpne : p ≠ 0 := by
    intro hz
    simp [hz] at hp
  change unitArea n (closedRadiusNeighborhood (CapDistance.closedPoleCap n p 0) t) ≤ _
  rw [CapDistance.canonical_cap_closed_open_neighborhood_area hn p hpne 0 hpos t ht]
  change unitArea n {x | infDist x H < t} ≤ _
  rw [← hunion, hdir.measure_iUnion]
  apply iSup_le
  intro q
  exact ArbitraryArea.arbitrary_half_mass_hemisphere_smaller_neighborhood_bound
    hn p hp A harea q.property

theorem norm_one_half_area_hemisphere_comparison
    (A : Set NormSphereOne) (hA : (1 / 2 : ℝ) ≤ (unitArea 1 A).toReal)
    (t : ℝ) (ht : 0 ≤ t) :
    unitArea 1 (closedRadiusNeighborhood {x : NormSphereOne | x.val 0 ≤ 0} t) ≤
      unitArea 1 (closedRadiusNeighborhood A t) := by
  let e := metricToNormSphere 1
  let : IsProbabilityMeasure sphereLaw :=
    NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure_isProbabilityMeasure (by decide)
  have hmap (B : Set NormSphereOne) : unitArea 1 B = sphereLaw (e ⁻¹' B) :=
    e.measurableEmbedding.map_apply sphereLaw B
  have hd (x y : UnitSphereOne) : dist (e x) (e y) = dist x y := rfl
  have hpre (B : Set NormSphereOne) :
      e ⁻¹' closedRadiusNeighborhood B t = witnessedNeighborhood (e ⁻¹' B) t := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨e.symm y, ?_, ?_⟩
      · simpa only [mem_preimage, e.apply_symm_apply] using hy
      · rw [← hd]
        simpa only [e.apply_symm_apply] using hxy
    · rintro ⟨y, hy, hxy⟩
      exact ⟨e y, hy, by simpa only [hd] using hxy⟩
  have hH : e ⁻¹' {x : NormSphereOne | x.val 0 ≤ 0} = hemisphere := rfl
  have hB : (1 / 2 : ℝ≥0∞) ≤ sphereLaw (e ⁻¹' A) := by
    apply (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top sphereLaw _)).mp
    simpa only [hmap, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using hA
  rw [hmap, hmap, hpre, hpre, hH]
  exact two_point_half_area_hemisphere_comparison (e ⁻¹' A) hB t ht

theorem unit_first_coordinate_half_mass (n : ℕ) (hn : 0 < n) :
    (unitArea n {x : RadiusSphere (Euclidean n) 1 | x.val ⟨0, hn⟩ ≤ 0}).toReal = 1 / 2 := by
  let p : Euclidean n := EuclideanSpace.single ⟨0, hn⟩ 1
  simpa [p, EuclideanSpace.inner_single_left (𝕜 := ℝ)] using
    HalfArea.canonical_lower_hemisphere_mass hn p (by simp [p])

theorem unit_first_coordinate_half_area_comparison (n : ℕ) (hn : 0 < n)
    (A : Set (RadiusSphere (Euclidean n) 1))
    (hA : (1 / 2 : ℝ) ≤ (unitArea n A).toReal) (t : ℝ) (ht : 0 ≤ t) :
    unitArea n (closedRadiusNeighborhood {x | x.val ⟨0, hn⟩ ≤ 0} t) ≤
      unitArea n (closedRadiusNeighborhood A t) := by
  let := CanonicalLaw.unitArea_probability hn
  by_cases htpos : 0 < t
  · by_cases hn2 : 2 ≤ n
    · let p : Euclidean n := EuclideanSpace.single ⟨0, hn⟩ 1
      simpa [p, EuclideanSpace.inner_single_left (𝕜 := ℝ)] using
        arbitrary_half_mass_hemisphere_same_neighborhood_bound hn2 p (by simp [p]) A hA t htpos
    · have hn1 : n = 1 := by omega
      subst n
      exact norm_one_half_area_hemisphere_comparison A hA t ht
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt htpos) ht
    subst t
    rw [closedRadiusNeighborhood_zero, closedRadiusNeighborhood_zero]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [unit_first_coordinate_half_mass n hn]
    exact hA

theorem radius_first_coordinate_half_area_comparison (n : ℕ) (hn : 0 < n)
    (R : ℝ) (hR : 0 < R) (A : Set (RadiusSphere (Euclidean n) R))
    (hA : (1 / 2 : ℝ) ≤ (area n R hR A).toReal) (t : ℝ) (ht : 0 ≤ t) :
    area n R hR (closedRadiusNeighborhood {x | x.val ⟨0, hn⟩ ≤ 0} t) ≤
      area n R hR (closedRadiusNeighborhood A t) := by
  have hH : (radiusScale R hR) ⁻¹' {x : RadiusSphere (Euclidean n) R | x.val ⟨0, hn⟩ ≤ 0} =
      {x : RadiusSphere (Euclidean n) 1 | x.val ⟨0, hn⟩ ≤ 0} := by
    ext x
    change R * x.val ⟨0, hn⟩ ≤ 0 ↔ x.val ⟨0, hn⟩ ≤ 0
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ hR :
      R * x.val ⟨0, hn⟩ ≤ R * 0 ↔ x.val ⟨0, hn⟩ ≤ 0)
  rw [RadialScaling.area_witnessedNeighborhood, RadialScaling.area_witnessedNeighborhood, hH]
  apply unit_first_coordinate_half_area_comparison n hn
  · simpa only [RadialScaling.area_apply] using hA
  · exact div_nonneg ht hR.le

/-- Every positive-radius first-coordinate hemisphere has normalized outer area one half. -/
theorem radius_first_coordinate_half_mass (n : ℕ) (hn : 0 < n)
    (R : ℝ) (hR : 0 < R) :
    (area n R hR {x : RadiusSphere (Euclidean n) R | x.val ⟨0, hn⟩ ≤ 0}).toReal = 1 / 2 := by
  rw [RadialScaling.area_apply]
  have hH : (radiusScale R hR) ⁻¹' {x : RadiusSphere (Euclidean n) R | x.val ⟨0, hn⟩ ≤ 0} =
      {x : RadiusSphere (Euclidean n) 1 | x.val ⟨0, hn⟩ ≤ 0} := by
    ext x
    change R * x.val ⟨0, hn⟩ ≤ 0 ↔ x.val ⟨0, hn⟩ ≤ 0
    simpa only [mul_zero] using (mul_le_mul_iff_right₀ hR :
      R * x.val ⟨0, hn⟩ ≤ R * 0 ↔ x.val ⟨0, hn⟩ ≤ 0)
  rw [hH]
  exact unit_first_coordinate_half_mass n hn

end NumStability.HDP.Metric.Sphere.HemisphereComparison
