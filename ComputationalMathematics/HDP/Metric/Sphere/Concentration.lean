import ComputationalMathematics.HDP.Metric.Sphere.CapMeasure
import ComputationalMathematics.HDP.Metric.Sphere.RadialScaling
import ComputationalMathematics.HDP.Vector.SphericalSubGaussian
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Spherical half-set expansion

Compact rearrangement extends to arbitrary outer-area half-sets through closure
and smaller-radius witnesses. Linear cap tails yield a universal Gaussian
expansion rate in every positive dimension, with the dimension-one and radius-zero
cases explicit. Positive radial scaling gives the radius-sqrt(n) formulation.
-/

noncomputable section
open Filter Set MeasureTheory
open _root_.Metric
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators BoundedContinuousFunction Pointwise
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geometry
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.ArbitraryArea
open Set Metric MeasureTheory
open scoped InnerProductSpace
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.HalfArea

/-- Arbitrary sets retain actual distance witnesses at any strictly larger radius. -/
theorem witnessed_closure_neighborhood_subset_larger {X : Type*} [PseudoMetricSpace X]
    (A : Set X) {s t : ℝ} (hst : s < t) :
    closedRadiusNeighborhood (closure A) s ⊆ closedRadiusNeighborhood A t := by
  rintro x ⟨y,hy,hxy⟩
  obtain ⟨a,ha,hya⟩ := Metric.mem_closure_iff.mp hy (t-s) (sub_pos.mpr hst)
  refine ⟨a,ha,?_⟩
  have htriangle := dist_triangle x y a
  linarith

/-- The compact comparison extends to EVERY A, without a measurability premise,
at a smaller hemisphere radius. This is an outer-measure statement. -/
theorem arbitrary_half_mass_hemisphere_smaller_neighborhood_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (A : Set (RadiusSphere (Euclidean n) 1))
    (harea : 1/2 ≤ (unitArea n A).toReal) {s t : ℝ} (hst : s < t) :
    unitArea n (closedRadiusNeighborhood {x | ⟪p,x.val⟫_ℝ ≤ 0} s) ≤
      unitArea n (closedRadiusNeighborhood A t) := by
  let := unitArea_probability (show 0 < n by omega)
  have hclarea : 1/2 ≤ (unitArea n (closure A)).toReal :=
    harea.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono subset_closure))
  have hcomp := compact_half_mass_hemisphere_neighborhood_bound hn p hp (closure A)
    isClosed_closure.isCompact hclarea s
  exact hcomp.trans (measure_mono (witnessed_closure_neighborhood_subset_larger A hst))

/-- A continuous scalar lower bound established at every smaller nonnegative
radius passes to the original radius without assuming closed neighborhoods. -/
theorem continuous_lower_bound_from_smaller_radii (q : ℝ → ℝ) (hq : Continuous q)
    (b t : ℝ) (ht : 0 < t) (hbound : ∀ s ∈ Ico 0 t, q s ≤ b) : q t ≤ b := by
  have hc : IsClosed {s : ℝ | q s ≤ b} := isClosed_le hq continuous_const
  have hsub : Ico 0 t ⊆ {s | q s ≤ b} := fun s hs => hbound s hs
  have hmem : t ∈ closure (Ico (0 : ℝ) t) := by
    rw [closure_Ico (ne_of_lt ht)]
    exact ⟨ht.le,le_rfl⟩
  exact (hc.closure_subset_iff.mpr hsub) hmem

/-- A universal Gaussian prefactor four is reduced to two using the probability
bound one. The exponential constant is paid for explicitly. -/
theorem gaussian_prefactor_four_to_two (p z : ℝ) (hp : p ≤ 1)
    (hbound : p ≤ 4 * Real.exp (-z)) : p ≤ 2 * Real.exp (-(z/2)) := by
  by_cases hlarge : 1 ≤ 2 * Real.exp (-(z/2))
  · exact hp.trans hlarge
  · have hb : 2 * Real.exp (-(z/2)) < 1 := lt_of_not_ge hlarge
    have heq : Real.exp (-z) = Real.exp (-(z/2)) ^ 2 := by
      rw [pow_two,←Real.exp_add]
      (congr 1; ring)
    rw [heq] at hbound
    have hpos := Real.exp_pos (-(z/2))
    nlinarith
end NumStability.HDP.Metric.Sphere.ArbitraryArea

namespace NumStability.HDP.Metric.Sphere.CapTail
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal InnerProductSpace BigOperators
/-- The unit sphere of the Euclidean space `ℝⁿ`, as a metric sphere. -/
abbrev MetricUnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
/-- The normalized uniform surface measure on the unit sphere of `ℝⁿ`. -/
abbrev unitSphereLaw (n : ℕ) : Measure (MetricUnitSphere n) :=
  @NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n

/-- This fixed cap is measurable on the genuine sphere subtype. -/
theorem measurable_bad_cap {n : ℕ} (u : MetricUnitSphere n) (ε : ℝ) :
    MeasurableSet {v : MetricUnitSphere n |
      ε < |inner ℝ (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n))|} := by
  apply measurableSet_lt measurable_const
  fun_prop

/-- Coordinate form with the actual real Euclidean inner product. -/
theorem euclidean_inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ i, v i * u i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Uniform bad-cap estimate from published Chapter3 linear marginals.
The universal a is selected before dimension, fixed point and epsilon.
No spherical isoperimetry or nonlinear concentration hypothesis occurs. -/
theorem canonical_unit_sphere_bad_cap_tail :
    ∃ a : ℝ, 0 < a ∧ ∀ (n : ℕ), 0 < n →
      ∀ (u : MetricUnitSphere n) (ε : ℝ), 0 ≤ ε →
        (unitSphereLaw n).real {v : MetricUnitSphere n |
          ε < |inner ℝ (u : EuclideanSpace ℝ (Fin n))
            (v : EuclideanSpace ℝ (Fin n))|} ≤
          4 * Real.exp (-(a * ε ^ 2 * (n : ℝ))) := by
  rcases NumStability.HDP.Vector.Spherical.gaussianDirection_marginal_tail_four with
    ⟨a, ha, htail⟩
  refine ⟨a, ha, ?_⟩
  intro n hn u ε hε
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let q : NumStability.HDP.Vector.SubGaussian.UnitDirection (d + 1) :=
    ⟨WithLp.ofLp (u : EuclideanSpace ℝ (Fin (d + 1))), by
      rw [← NumStability.HDP.Vector.Spherical.norm_toLp_eq_vecNorm2]
      have hu : dist (u : EuclideanSpace ℝ (Fin (d + 1))) 0 = 1 := u.property
      rw [dist_zero_right] at hu
      exact hu⟩
  let ν := NumStability.standardGaussianVectorMeasure (d + 1)
  let G := NumStability.gaussianUnitDirection d
  let A : Set (MetricUnitSphere (d + 1)) :=
    {v | ε < |inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1)))
      (v : EuclideanSpace ℝ (Fin (d + 1)))|}
  have hA : MeasurableSet A := measurable_bad_cap u ε
  have hlaw := NumStability.HDP.Vector.Gaussian.hasLaw_gaussianUnitDirection_of_isStandardNormal
    d (NumStability.HDP.Vector.Gaussian.canonical_isStandardNormal (d + 1))
  have hmass : (unitSphereLaw (d + 1)).real A = ν.real (G ⁻¹' A) := by
    unfold Measure.real
    congr 1
    change (NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure) A = ν (G ⁻¹' A)
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA]
  have hs : 0 < Real.sqrt (d + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hformula (z : Fin (d + 1) → ℝ) :
      NumStability.HDP.Vector.linearMarginal
          (fun i z => NumStability.HDP.Vector.Spherical.gaussianDirectionVector d z i) q.1 z =
        Real.sqrt (d + 1) * inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1)))
          (G z : EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [euclidean_inner_eq_sum]
    simp only [NumStability.HDP.Vector.linearMarginal,
      NumStability.HDP.Vector.Spherical.gaussianDirectionVector, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [q, G]
    ring
  have hsub : G ⁻¹' A ⊆ {z |
      |NumStability.HDP.Vector.linearMarginal
          (fun i z => NumStability.HDP.Vector.Spherical.gaussianDirectionVector d z i) q.1 z| ≥
        ε * Real.sqrt (d + 1)} := by
    intro z hz
    change ε < |inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1)))
      (G z : EuclideanSpace ℝ (Fin (d + 1)))| at hz
    change |NumStability.HDP.Vector.linearMarginal
      (fun i z => NumStability.HDP.Vector.Spherical.gaussianDirectionVector d z i) q.1 z| ≥ _
    rw [hformula, abs_mul, abs_of_pos hs]
    exact (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hz.le hs.le)
  have hbound := htail d q (ε * Real.sqrt (d + 1)) (mul_nonneg hε hs.le)
  have hsq : (ε * Real.sqrt (d + 1 : ℝ)) ^ 2 = ε ^ 2 * (d + 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  change (unitSphereLaw (d + 1)).real A ≤ _
  rw [hmass]
  calc
    ν.real (G ⁻¹' A) ≤ ν.real {z |
      |NumStability.HDP.Vector.linearMarginal
          (fun i z => NumStability.HDP.Vector.Spherical.gaussianDirectionVector d z i) q.1 z| ≥
        ε * Real.sqrt (d + 1)} := measureReal_mono hsub
    _ ≤ 4 * Real.exp (-(a * (ε * Real.sqrt (d + 1)) ^ 2)) := hbound
    _ = 4 * Real.exp (-(a * ε ^ 2 * (↑(d + 1) : ℝ))) := by
      rw [hsq]
      congr 2
      push_cast
      ring

end NumStability.HDP.Metric.Sphere.CapTail


namespace NumStability.HDP.Metric.Sphere.Concentration
open Set Metric MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.ArbitraryArea

/-- Reflection gives a genuine hemisphere witness with the universal factor2. -/
theorem unit_hemisphere_contains_sublevel {n : ℕ} (p : Euclidean n)
    (hp : ‖p‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ s/2} ⊆
      closedRadiusNeighborhood {x | ⟪p,x.val⟫_ℝ ≤ 0} s := by
  intro x hx
  obtain ⟨y,hy,hyinner,hxy⟩ := NumStability.HDP.Metric.Sphere.Geometry.hemisphere_factor_two
    x.val p hp hs (by simpa only [real_inner_comm, Set.mem_ofPred_eq] using hx)
  let y' : RadiusSphere (Euclidean n) 1 := ⟨y,hy.trans x.property⟩
  refine ⟨y',?_,hxy⟩
  simpa only [real_inner_comm, Set.mem_ofPred_eq] using hyinner

/-- Actual unit-sphere cap tail transported across the exact carrier homeomorphism. -/
theorem norm_unit_bad_cap_tail :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 0 < n → ∀ (p : Euclidean n), ‖p‖ = 1 →
      ∀ ε : ℝ, 0 ≤ ε →
        (unitArea n).real {x : RadiusSphere (Euclidean n) 1 | ε < |⟪p,x.val⟫_ℝ|} ≤
          4 * Real.exp (-(a * ε ^ 2 * n)) := by
  obtain ⟨a,ha,htail⟩ := NumStability.HDP.Metric.Sphere.CapTail.canonical_unit_sphere_bad_cap_tail
  refine ⟨a,ha,?_⟩
  intro n hn p hp ε hε
  have hm : MeasurableSet {x : RadiusSphere (Euclidean n) 1 | ε < |⟪p,x.val⟫_ℝ|} := by
    apply measurableSet_lt measurable_const
    fun_prop
  rw [unitArea,map_measureReal_apply (metricToNormSphere n).continuous.measurable hm]
  have hval (x : Metric.sphere (0 : Euclidean n) 1) :
      ((metricToNormSphere n) x).val = x.val := WithLp.toLp_ofLp 2 x.val
  have hpre : (metricToNormSphere n) ⁻¹'
      {x : RadiusSphere (Euclidean n) 1 | ε < |⟪p,x.val⟫_ℝ|} =
      {v : Metric.sphere (0 : Euclidean n) 1 | ε < |⟪p, (v : Euclidean n)⟫_ℝ|} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hval]
  rw [hpre]
  exact htail n hn ⟨p,by simpa only [Metric.mem_sphere,dist_zero_right] using hp⟩ ε hε

/-- Every arbitrary half-area set expands at a universal Gaussian rate.
No measurability of A or of its actual-witness neighborhood is assumed. -/
theorem unit_sphere_blowup :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ (p : Euclidean n), ‖p‖ = 1 →
      ∀ A : Set (RadiusSphere (Euclidean n) 1),
        1/2 ≤ (unitArea n A).toReal → ∀ t : ℝ, 0 ≤ t →
          1 - 2 * Real.exp (-(c * (n : ℝ) * t ^ 2)) ≤
            (unitArea n (closedRadiusNeighborhood A t)).toReal := by
  obtain ⟨a,ha,htail⟩ := norm_unit_bad_cap_tail
  refine ⟨a/8,by positivity,?_⟩
  intro n hn p hp A hA t ht
  let μ := unitArea n
  let := unitArea_probability (show 0 < n by omega)
  by_cases htpos : 0 < t
  · have hsmall (s : ℝ) (hs : s ∈ Ico 0 t) :
        1 - 4 * Real.exp (-(a * (n : ℝ) * s ^ 2 / 4)) ≤
          (μ (closedRadiusNeighborhood A t)).toReal := by
      let D : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p,x.val⟫_ℝ ≤ s/2}
      let B : Set (RadiusSphere (Euclidean n) 1) := {x | s/2 < |⟪p,x.val⟫_ℝ|}
      have hDmeas : MeasurableSet D := (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
      have hcomplsub : Dᶜ ⊆ B := by
        intro x hx
        have hheight : s/2 < ⟪p,x.val⟫_ℝ := lt_of_not_ge hx
        exact hheight.trans_le (le_abs_self _)
      have htailbound := htail n (by omega) p hp (s/2) (by linarith [hs.1])
      have hform : -(a * (s/2)^2 * (n : ℝ)) = -(a * (n : ℝ) * s^2 / 4) := by ring
      rw [hform] at htailbound
      have hbad : μ.real Dᶜ ≤ 4 * Real.exp (-(a * (n : ℝ) * s^2 / 4)) :=
        (measureReal_mono hcomplsub).trans htailbound
      have hadd := probReal_add_probReal_compl (μ := μ) hDmeas
      have hDsub : D ⊆ closedRadiusNeighborhood {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ 0} s :=
        unit_hemisphere_contains_sublevel p hp hs.1
      have hcomp := arbitrary_half_mass_hemisphere_smaller_neighborhood_bound hn p hp A hA hs.2
      have hmeasure : μ.real D ≤ (μ (closedRadiusNeighborhood A t)).toReal :=
        (measureReal_mono hDsub).trans (ENNReal.toReal_mono (measure_ne_top μ _) hcomp)
      linarith
    have hlimit := continuous_lower_bound_from_smaller_radii
      (fun s : ℝ => 1 - 4 * Real.exp (-(a * (n : ℝ) * s^2 / 4))) (by fun_prop)
      (μ (closedRadiusNeighborhood A t)).toReal t htpos hsmall
    have hp1 : 1 - (μ (closedRadiusNeighborhood A t)).toReal ≤ 1 := by
      have hz := ENNReal.toReal_nonneg (a := μ (closedRadiusNeighborhood A t))
      linarith
    have hb : 1 - (μ (closedRadiusNeighborhood A t)).toReal ≤
        4 * Real.exp (-(a * (n : ℝ) * t^2 / 4)) := by linarith
    have hpref := gaussian_prefactor_four_to_two _ (a * (n : ℝ) * t^2 / 4) hp1 hb
    have heq : -(a * (n : ℝ) * t^2 / 4 / 2) = -(a/8 * (n : ℝ) * t^2) := by ring
    rw [heq] at hpref
    linarith
  · have htzero : t = 0 := le_antisymm (le_of_not_gt htpos) ht
    subst t
    simp only [zero_pow (by norm_num : 2 ≠ 0),mul_zero,neg_zero,Real.exp_zero,mul_one]
    have := ENNReal.toReal_nonneg (a := μ (closedRadiusNeighborhood A 0))
    linarith
end NumStability.HDP.Metric.Sphere.Concentration

namespace NumStability.HDP.Metric.Sphere.Concentration
open Set Metric MeasureTheory
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw

/-- The dimension-one case follows from diameter two and a smaller universal
constant. The same Gaussian bound therefore holds in every positive dimension. -/
theorem unit_sphere_blowup_all_positive_dimensions :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ (p : Euclidean n), ‖p‖ = 1 →
      ∀ A : Set (RadiusSphere (Euclidean n) 1),
        1/2 ≤ (unitArea n A).toReal → ∀ t : ℝ, 0 ≤ t →
          1 - 2 * Real.exp (-(c * (n : ℝ) * t ^ 2)) ≤
            (unitArea n (closedRadiusNeighborhood A t)).toReal := by
  obtain ⟨c,hc,hmain⟩ := unit_sphere_blowup
  refine ⟨min c (1/8),lt_min hc (by norm_num),?_⟩
  intro n hn p hp A hA t ht
  by_cases hn2 : 2 ≤ n
  · have hb := hmain n hn2 p hp A hA t ht
    have hcoef : min c (1/8) * (n : ℝ) * t^2 ≤ c * (n : ℝ) * t^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left c (1/8)) (Nat.cast_nonneg n))
        (sq_nonneg t)
    have he := Real.exp_le_exp.mpr (neg_le_neg hcoef)
    linarith
  · have hn1 : n = 1 := by omega
    subst n
    simp only [Nat.cast_one,mul_one] at ⊢
    by_cases hlarge : 2 ≤ t
    · have hne : A.Nonempty := by
        by_contra hh
        have hz : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hh
        simp only [hz,measure_empty,ENNReal.toReal_zero] at hA
        norm_num at hA
      obtain ⟨y,hy⟩ := hne
      have hall : closedRadiusNeighborhood A t = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        refine ⟨y,hy,?_⟩
        change dist x.val y.val ≤ t
        calc
          dist x.val y.val ≤ ‖x.val‖ + ‖y.val‖ := dist_le_norm_add_norm _ _
          _ = 2 := by rw [x.property,y.property]; norm_num
          _ ≤ t := hlarge
      let := unitArea_probability (by norm_num : 0 < (1 : ℕ))
      rw [hall,measure_univ,ENNReal.toReal_one]
      have he := Real.exp_pos (-(min c (1/8) * t^2))
      linarith
    · have ht2 : t < 2 := lt_of_not_ge hlarge
      have hcoef : min c (1/8) * t^2 ≤ (1:ℝ)/2 := by
        calc
          min c (1/8) * t^2 ≤ (1/8) * t^2 :=
            mul_le_mul_of_nonneg_right (min_le_right c (1/8)) (sq_nonneg t)
          _ ≤ 1/2 := by nlinarith
      have hexp := Real.add_one_le_exp (-(min c (1/8) * t^2))
      have hnonneg := ENNReal.toReal_nonneg
        (a := unitArea 1 (closedRadiusNeighborhood A t))
      nlinarith
end NumStability.HDP.Metric.Sphere.Concentration


namespace NumStability.HDP.Metric.Sphere.Concentration
open Set Metric MeasureTheory
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.RadialScaling

/-- The actual witnessed-neighborhood blowup on the radius-sqrt(n) sphere,
with universal c before dimension, arbitrary sets and nonnegative radii. -/
theorem sqrt_dimension_sphere_blowup :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n),
      ∀ A : Set (RadiusSphere (Euclidean n) (Real.sqrt n)),
        1/2 ≤ (area n (Real.sqrt n) (sqrt_dimension_pos hn) A).toReal →
        ∀ t : ℝ, 0 ≤ t →
          1 - 2 * Real.exp (-(c * t ^ 2)) ≤
            (area n (Real.sqrt n) (sqrt_dimension_pos hn)
              (closedRadiusNeighborhood A t)).toReal := by
  obtain ⟨c,hc,hunit⟩ :=
    NumStability.HDP.Metric.Sphere.Concentration.unit_sphere_blowup_all_positive_dimensions
  refine ⟨c,hc,?_⟩
  intro n hn A hA t ht
  let R := Real.sqrt (n : ℝ)
  have hR : 0 < R := sqrt_dimension_pos hn
  let p : Euclidean n := EuclideanSpace.single (⟨0,hn⟩ : Fin n) 1
  have hp : ‖p‖ = 1 := by simp [p,PiLp.norm_single]
  have harea : 1/2 ≤
      (unitArea n ((radiusScale R hR) ⁻¹' A)).toReal := by
    simpa only [area_apply] using hA
  have hb := hunit n hn p hp ((radiusScale R hR) ⁻¹' A) harea
    (t/R) (div_nonneg ht hR.le)
  have hs : R ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have heq : c * (n : ℝ) * (t/R)^2 = c * t^2 := by
    rw [div_pow,←hs]
    field_simp
  rw [heq] at hb
  rw [area_witnessedNeighborhood]
  exact hb
end NumStability.HDP.Metric.Sphere.Concentration
