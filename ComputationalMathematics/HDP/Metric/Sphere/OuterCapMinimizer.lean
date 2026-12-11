import ComputationalMathematics.HDP.Metric.Sphere.CapComparison
import ComputationalMathematics.HDP.Metric.Sphere.CapMeasure
import ComputationalMathematics.HDP.Metric.Sphere.TwoPoint
import ComputationalMathematics.HDP.Metric.NeighborhoodExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Spherical cap minimizers for arbitrary outer-area sets

For every subset of a positive-radius Euclidean sphere in positive dimension,
one closed linear cap has the same canonical outer area and minimizes every
positive-radius witnessed neighborhood. No measurability or regularity of the
competitor is assumed. Zero area selects an empty cap, and full area selects
the whole sphere; the two-point sphere is included.

A height cut of the compact closure has exactly the competitor's outer area.
Compact cap rearrangement then selects one threshold before all neighborhood
radii. Null positive cap-distance levels and smaller-radius closure witnesses
transfer its comparison to the original arbitrary set. Exact radial transport
handles every positive sphere radius.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Topology
namespace NumStability.HDP.Metric.Sphere.OuterCapMinimizer
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.CapComparison

/-- A finite real law without height atoms has a continuous cumulative mass.
The proof is actual bounded-indicator dominated convergence. -/
private lemma continuous_height_cut {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℝ) (hf : Measurable f)
    (hnull : ∀ b : ℝ, ν {x | f x = b} = 0) :
    Continuous (fun b : ℝ => ν.real {x | f x ≤ b}) := by
  classical
  let F : ℝ → X → ℝ := fun b => {x | f x ≤ b}.indicator (fun _ => 1)
  have hmeas (b : ℝ) : AEStronglyMeasurable (F b) ν :=
    aestronglyMeasurable_const.indicator (measurableSet_le hf measurable_const)
  have hbound (b : ℝ) : ∀ᵐ x ∂ν, ‖F b x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    by_cases h : f x ≤ b <;> simp [F, h]
  have hint (b : ℝ) : (∫ x, F b x ∂ν) = ν.real {x | f x ≤ b} :=
    integral_indicator_one (measurableSet_le hf measurable_const)
  apply continuous_iff_continuousAt.mpr
  intro b
  have hne : ∀ᵐ x ∂ν, f x ≠ b := by
    simpa only [ae_iff, not_not] using hnull b
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun t => F t x) (𝓝 b) (𝓝 (F b x)) := by
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have heq : (fun t => F t x) =ᶠ[𝓝 b] (fun _ => 1) := by
        filter_upwards [eventually_gt_nhds hx] with t ht
        simp [F, ht.le]
      simpa [F, hx.le] using (tendsto_const_nhds.congr' heq.symm)
    · have heq : (fun t => F t x) =ᶠ[𝓝 b] (fun _ => 0) := by
        filter_upwards [eventually_lt_nhds hx] with t ht
        simp [F, not_le_of_gt ht]
      simpa [F, not_le_of_gt hx] using (tendsto_const_nhds.congr' heq.symm)
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ : X => (1 : ℝ))
    (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hbound)
    (integrable_const (1 : ℝ)) hlim
  simpa only [hint] using! h

/-- A compact height cut of closure A has exactly A's outer mass. This never
uses an invalid inner approximation of a nonmeasurable A. -/
private lemma compact_exact_outer_mass_in_closure (n : ℕ) (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (A : Set (RadiusSphere (Euclidean n) 1)) :
    ∃ K : Set (RadiusSphere (Euclidean n) 1), IsCompact K ∧ K ⊆ closure A ∧ unitArea n K = unitArea n A := by
  let := CanonicalLaw.unitArea_probability (show 0 < n by omega)
  let μ := unitArea n
  let C := closure A
  let ν := μ.restrict C
  let height : RadiusSphere (Euclidean n) 1 → ℝ := fun x => inner ℝ p x.val
  have hf : Measurable height := by fun_prop
  have hnull (b : ℝ) : ν {x | height x = b} = 0 := by
    apply le_antisymm ?_ bot_le
    calc
      _ ≤ μ {x | height x = b} := Measure.restrict_apply_le C _
      _ = 0 := CapMeasure.unitArea_height_level_null hn p hp b
  let F : ℝ → ℝ := fun b => ν.real {x | height x ≤ b}
  have hF : Continuous F := continuous_height_cut ν height hf hnull
  have hheight (x : RadiusSphere (Euclidean n) 1) : -‖p‖ ≤ height x ∧ height x ≤ ‖p‖ := by
    have h := abs_real_inner_le_norm p x.val
    rw [x.property, mul_one] at h
    exact abs_le.mp h
  have hlow : F (-‖p‖) = 0 := by
    have hz : ν {x | height x ≤ -‖p‖} = 0 := by
      apply measure_mono_null ?_ (hnull (-‖p‖))
      intro x hx
      exact le_antisymm hx (hheight x).1
    change (ν {x | height x ≤ -‖p‖}).toReal = 0
    rw [hz, ENNReal.toReal_zero]
  have hhigh : F ‖p‖ = μ.real C := by
    have hs : {x : RadiusSphere (Euclidean n) 1 | height x ≤ ‖p‖} = Set.univ :=
      Set.eq_univ_of_forall (fun x => (hheight x).2)
    change (ν {x | height x ≤ ‖p‖}).toReal = (μ C).toReal
    rw [hs]
    simp [ν]
  have hm : μ.real A ≤ μ.real C := measureReal_mono (μ := μ) subset_closure
  obtain ⟨b, hb, hFb⟩ := (intermediate_value_Icc
    (show -‖p‖ ≤ ‖p‖ by linarith [norm_nonneg p]) hF.continuousOn)
    (show μ.real A ∈ Set.Icc (F (-‖p‖)) (F ‖p‖) by rw [hlow, hhigh]; exact ⟨ENNReal.toReal_nonneg, hm⟩)
  let K : Set (RadiusSphere (Euclidean n) 1) := C ∩ {x | height x ≤ b}
  have hKcompact : IsCompact K :=
    isClosed_closure.isCompact.inter_right (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const)
  have hreal : μ.real K = μ.real A := by
    calc
      _ = F b := by
        change (μ (C ∩ {x | height x ≤ b})).toReal =
          ((μ.restrict C) {x | height x ≤ b}).toReal
        rw [Measure.restrict_apply (measurableSet_le hf measurable_const),
          Set.inter_comm C {x | height x ≤ b}]
      _ = μ.real A := hFb
  have heq : μ K = μ A := by
    have h := congrArg ENNReal.ofReal hreal
    simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ K),
      ENNReal.ofReal_toReal (measure_ne_top μ A)] using h
  exact ⟨K, hKcompact, Set.inter_subset_left, heq⟩

/-- Fixed compact comparisons at all smaller radii transfer to arbitrary A.
Only the reference cap's actual positive-radius boundary identity is used. -/
private lemma comparison_of_compact_inside_closure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (H K A : Set X)
    (hK : K ⊆ closure A)
    (hcompare : ∀ s : ℝ, μ (closedRadiusNeighborhood H s) ≤ μ (closedRadiusNeighborhood K s))
    (t : ℝ)
    (hboundary : μ (closedRadiusNeighborhood H t) = μ {x | ∃ y ∈ H, dist x y < t}) :
    μ (closedRadiusNeighborhood H t) ≤ μ (closedRadiusNeighborhood A t) := by
  let I := {q : ℚ // (q : ℝ) < t}
  let F : I → Set X := fun q => closedRadiusNeighborhood H (q.val : ℝ)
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
  rw [hboundary, NeighborhoodExtension.open_neighborhood_eq_rational_union]
  change μ (⋃ q : I, F q) ≤ _
  rw [hdir.measure_iUnion]
  apply iSup_le
  intro q
  exact (hcompare q.val).trans ((measure_mono (closedRadiusNeighborhood_mono_set hK q.val)).trans
    (measure_mono (NeighborhoodExtension.closure_neighborhood_subset_larger A q.property)))

/-- Positive outer mass: one actual compact minimizer works at all epsilon>0. -/
private lemma unit_positive_outer_cap_minimizer (n : ℕ) (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (A : Set (RadiusSphere (Euclidean n) 1))
    (hA : 0 < unitArea n A) :
    ∃ a : ℝ, unitArea n (lowerCap n 1 p a) = unitArea n A ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        unitArea n (closedRadiusNeighborhood (lowerCap n 1 p a) epsilon) ≤
          unitArea n (closedRadiusNeighborhood A epsilon) := by
  obtain ⟨K, hKcompact, hKA, hmassK⟩ := compact_exact_outer_mass_in_closure n hn p hp A
  obtain ⟨a, hmass, hcomp⟩ := Isoperimetry.compact_cap_minimizer (by omega : 0 < n) p hp K hKcompact
  have hpos : 0 < unitArea n (CapDistance.closedPoleCap n p a) := by
    change 0 < unitArea n {x : RadiusSphere (Euclidean n) 1 | inner ℝ p x.val ≤ a}
    rw [hmass, hmassK]
    exact hA
  have hne : (CapDistance.closedPoleCap n p a).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨a, hmass.trans hmassK, ?_⟩
  intro epsilon he
  have hboundary : unitArea n (closedRadiusNeighborhood (CapDistance.closedPoleCap n p a) epsilon) =
      unitArea n {x : RadiusSphere (Euclidean n) 1 | ∃ y ∈ CapDistance.closedPoleCap n p a, dist x y < epsilon} := by
    rw [CapDistance.canonical_cap_closed_open_neighborhood_area hn p hp a hpos epsilon he]
    congr 1
    ext x
    exact infDist_lt_iff hne
  exact comparison_of_compact_inside_closure (unitArea n)
    (CapDistance.closedPoleCap n p a) K A hKA hcomp epsilon hboundary

/-- Full arbitrary-subset minimization on the actual canonical unit sphere.
The threshold is chosen BEFORE every positive neighborhood radius. -/
theorem unit_outer_cap_minimizer (n : ℕ) (hn : 0 < n)
    (p : Euclidean n) (hp : p ≠ 0) (A : Set (RadiusSphere (Euclidean n) 1)) :
    ∃ a : ℝ, unitArea n (lowerCap n 1 p a) = unitArea n A ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        unitArea n (closedRadiusNeighborhood (lowerCap n 1 p a) epsilon) ≤
          unitArea n (closedRadiusNeighborhood A epsilon) := by
  by_cases hn2 : 2 ≤ n
  · by_cases hz : unitArea n A = 0
    · refine ⟨-‖p‖ - 1, ?_, ?_⟩
      · rw [show lowerCap n 1 p (-‖p‖ - 1) = ∅ from Isoperimetry.empty_lower_cap n p, measure_empty, hz]
      · intro epsilon _
        rw [show lowerCap n 1 p (-‖p‖ - 1) = ∅ from Isoperimetry.empty_lower_cap n p,
          closedRadiusNeighborhood_empty, measure_empty]
        exact bot_le
    · exact unit_positive_outer_cap_minimizer n hn2 p hp A (bot_lt_iff_ne_bot.mpr hz)
  · have hn1 : n = 1 := by omega
    subst n
    let : Finite TwoPoint.UnitSphereOne := TwoPoint.finite_unitSphereOne
    let : Finite (RadiusSphere (Euclidean 1) 1) := Finite.of_surjective (metricToNormSphere 1) (metricToNormSphere 1).surjective
    obtain ⟨a, hmass, hcomp⟩ := Isoperimetry.compact_cap_minimizer hn p hp A (Set.toFinite A).isCompact
    exact ⟨a, hmass, fun epsilon _ => hcomp epsilon⟩

/-- Endpoint choices are literal: zero outer mass selects an EMPTY cap,
and full mass selects the full cap, while one threshold works at all radii. -/
theorem unit_outer_cap_minimizer_with_endpoints (n : ℕ) (hn : 0 < n)
    (p : Euclidean n) (hp : p ≠ 0) (A : Set (RadiusSphere (Euclidean n) 1)) :
    ∃ a : ℝ, (unitArea n A = 0 → a = -‖p‖ - 1) ∧
      (unitArea n A = 1 → a = ‖p‖) ∧
      unitArea n (lowerCap n 1 p a) = unitArea n A ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        unitArea n (closedRadiusNeighborhood (lowerCap n 1 p a) epsilon) ≤
          unitArea n (closedRadiusNeighborhood A epsilon) := by
  let := CanonicalLaw.unitArea_probability hn
  by_cases hz : unitArea n A = 0
  · refine ⟨-‖p‖ - 1, fun _ => rfl, ?_, ?_, ?_⟩
    · intro hfull
      exact False.elim (zero_ne_one (hz.symm.trans hfull))
    · rw [show lowerCap n 1 p (-‖p‖ - 1) = ∅ from Isoperimetry.empty_lower_cap n p, measure_empty, hz]
    · intro epsilon _
      rw [show lowerCap n 1 p (-‖p‖ - 1) = ∅ from Isoperimetry.empty_lower_cap n p,
        closedRadiusNeighborhood_empty, measure_empty]
      exact bot_le
  · by_cases hfull : unitArea n A = 1
    · have hcap : lowerCap n 1 p ‖p‖ = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        have h := abs_real_inner_le_norm p x.val
        rw [x.property, mul_one] at h
        exact (le_abs_self _).trans h
      obtain ⟨b, hmass, hcomp⟩ := unit_outer_cap_minimizer n hn p hp A
      refine ⟨‖p‖, fun h => False.elim (hz h), fun _ => rfl, ?_, ?_⟩
      · rw [hcap, measure_univ, hfull]
      · intro epsilon he
        have hbound : (1 : ℝ≥0∞) ≤ unitArea n (closedRadiusNeighborhood A epsilon) := by
          calc
            1 = unitArea n (lowerCap n 1 p b) := (hmass.trans hfull).symm
            _ ≤ unitArea n (closedRadiusNeighborhood (lowerCap n 1 p b) epsilon) :=
              measure_mono (subset_closedRadiusNeighborhood _ he.le)
            _ ≤ _ := hcomp epsilon he
        have hneigh : closedRadiusNeighborhood (Set.univ : Set (RadiusSphere (Euclidean n) 1)) epsilon = Set.univ := by
          apply Set.eq_univ_of_forall
          intro x
          exact ⟨x, Set.mem_univ x, by simpa using he.le⟩
        rw [hcap, hneigh, measure_univ]
        exact hbound
    · obtain ⟨a, hmass, hcomp⟩ := unit_outer_cap_minimizer n hn p hp A
      exact ⟨a, fun h => False.elim (hz h), fun h => False.elim (hfull h), hmass, hcomp⟩

/-- Exact radial transport gives every positive radius without changing the
canonical measure or the literal witnessed neighborhood. -/
theorem radius_outer_cap_minimizer (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R)
    (p : Euclidean n) (hp : p ≠ 0) (A : Set (RadiusSphere (Euclidean n) R)) :
    ∃ a : ℝ, area n R hR (lowerCap n R p a) = area n R hR A ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        area n R hR (closedRadiusNeighborhood (lowerCap n R p a) epsilon) ≤
          area n R hR (closedRadiusNeighborhood A epsilon) := by
  let e := radiusScale (E := Euclidean n) R hR
  obtain ⟨a, _, _, hmass, hcomp⟩ := unit_outer_cap_minimizer_with_endpoints n hn p hp (e ⁻¹' A)
  have hpre : e ⁻¹' lowerCap n R p (R * a) = lowerCap n 1 p a := by
    rw [radiusScale_preimage_lowerCap]
    congr 1
    field_simp [ne_of_gt hR]
  refine ⟨R * a, ?_, ?_⟩
  · rw [RadialScaling.area_apply, RadialScaling.area_apply]
    change unitArea n (e ⁻¹' lowerCap n R p (R * a)) = unitArea n (e ⁻¹' A)
    rw [hpre]
    exact hmass
  · intro epsilon he
    rw [RadialScaling.area_witnessedNeighborhood, RadialScaling.area_witnessedNeighborhood]
    change unitArea n (closedRadiusNeighborhood (e ⁻¹' lowerCap n R p (R * a)) (epsilon / R)) ≤ _
    rw [hpre]
    exact hcomp (epsilon / R) (div_pos he hR)

end NumStability.HDP.Metric.Sphere.OuterCapMinimizer
