import ComputationalMathematics.HDP.Metric.Sphere.PolarizationLaw
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-!
# Compact spherical cap rearrangement

Orbit closures preserve ranges and laws. A distance profile rearranges a compact
set into an equal-area closed lower cap with minimal witnessed-neighborhood area.
The empty-set case is explicit; arbitrary-set approximation is separate.
-/

noncomputable section
open Filter Set MeasureTheory
open _root_.Metric
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators BoundedContinuousFunction
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geometry
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.CapRearrangement
open Set Metric MeasureTheory
open scoped NNReal InnerProductSpace
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.OrbitLaw

section PairValues
variable {X : Type*}

/-- Exact range equality for a pair-sorting polarization. Shared-half points
must be fixed; they are retained, not removed as a null boundary. -/
theorem functionalPolarization_range_eq (σ : X → X)
    (hσ : Function.Involutive σ) (H : Set X)
    (hcover : ∀ x, x ∈ H ∨ σ x ∈ H)
    (hfixed : ∀ x, x ∈ H → σ x ∈ H → σ x = x) (f : X → ℝ) :
    range (functionalPolarization σ H f) = range f := by
  classical
  apply Subset.antisymm (functionalPolarization_range_subset σ H f)
  rintro c ⟨x, rfl⟩
  by_cases hx : x ∈ H
  · by_cases hσx : σ x ∈ H
    · refine ⟨x, ?_⟩
      rw [functionalPolarization_pos σ H f hx, hfixed x hx hσx, max_self]
    · rcases le_total (f x) (f (σ x)) with hle | hle
      · refine ⟨σ x, ?_⟩
        rw [functionalPolarization_neg σ H f hσx, hσ x, min_eq_right hle]
      · exact ⟨x, by rw [functionalPolarization_pos σ H f hx, max_eq_left hle]⟩
  · have hσx : σ x ∈ H := (hcover x).resolve_left hx
    rcases le_total (f x) (f (σ x)) with hle | hle
    · exact ⟨x, by rw [functionalPolarization_neg σ H f hx, min_eq_left hle]⟩
    · refine ⟨σ x, ?_⟩
      rw [functionalPolarization_pos σ H f hσx, hσ x, max_eq_right hle]

end PairValues

section FiniteRanges
variable {X I : Type*} [MetricSpace X]

/-- A strengthened version of the geometric shared-half observation needs no
measurable-space structure. Its proof is the actual four-point comparison. -/
theorem datum_shared_half_fixed (d : PolarizationDatum X) (x : X)
    (hx : 0 ≤ d.height x) (hσx : 0 ≤ d.height (d.sigma x)) : d.sigma x = x := by
  have h := d.same_half_dist x (d.sigma x) hx hσx
  rw [d.involutive x, dist_self] at h
  exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

theorem polarizeContinuous_range_eq (d : PolarizationDatum X) (f : C(X, ℝ)) :
    range ((polarizeContinuous d f : C(X, ℝ)) : X → ℝ) = range (f : X → ℝ) :=
  functionalPolarization_range_eq d.sigma d.involutive {x | 0 ≤ d.height x}
    d.half_cover (datum_shared_half_fixed d) f

theorem foldl_polarization_range_eq (D : I → PolarizationDatum X)
    (w : List I) (f : C(X, ℝ)) :
    range ((w.foldl (fun (g : C(X, ℝ)) i => polarizeContinuous (D i) g) f : C(X, ℝ)) : X → ℝ) =
      range (f : X → ℝ) := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    exact (ih (polarizeContinuous (D i) f)).trans (polarizeContinuous_range_eq (D i) f)

theorem finitePolarizationOrbit_range_eq (D : I → PolarizationDatum X)
    (f₀ g : C(X, ℝ)) (hg : g ∈ finitePolarizationOrbit D f₀) :
    range (g : X → ℝ) = range (f₀ : X → ℝ) := by
  rcases hg with ⟨w, rfl⟩
  exact foldl_polarization_range_eq D w f₀

end FiniteRanges

section ClosedRangeConstraints
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The attained-value constraint is closed: the equal-value incidence set in
C(X,R) × X is closed and projection along compact X is a closed map. -/
theorem isClosed_attains_value (c : ℝ) :
    IsClosed {g : C(X, ℝ) | ∃ x : X, g x = c} := by
  let F : Set (C(X, ℝ) × X) := {q | q.1 q.2 = c}
  have hF : IsClosed F := isClosed_eq
    (show Continuous (fun q : C(X, ℝ) × X => q.1 q.2) from continuous_eval)
    continuous_const
  have heq : Prod.fst '' F = {g : C(X, ℝ) | ∃ x : X, g x = c} := by
    ext g
    constructor
    · rintro ⟨⟨h, x⟩, hx, rfl⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨(g, x), hx, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace F hF

omit [CompactSpace X] in
theorem isClosed_values_in_closed_set (K : Set ℝ) (hK : IsClosed K) :
    IsClosed {g : C(X, ℝ) | ∀ x, g x ∈ K} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => IsClosed.preimage (continuous_eval_const x) hK

end ClosedRangeConstraints

section CompactOrbitRanges
variable {X I : Type*} [MetricSpace X] [CompactSpace X]

/-- Both inclusions survive the actual uniform closure. The reverse inclusion
uses closed attained-value fibers; compact range containment gives the forward
inclusion. No measure, full-support or Lipschitz hypothesis is required. -/
theorem closure_finitePolarizationOrbit_range_eq (D : I → PolarizationDatum X)
    (f₀ g : C(X, ℝ)) (hg : g ∈ closure (finitePolarizationOrbit D f₀)) :
    range (g : X → ℝ) = range (f₀ : X → ℝ) := by
  have hforward : closure (finitePolarizationOrbit D f₀) ⊆
      {h : C(X, ℝ) | ∀ x, h x ∈ range (f₀ : X → ℝ)} := by
    apply closure_minimal
    · intro h hh x
      rw [← finitePolarizationOrbit_range_eq D f₀ h hh]
      exact mem_range_self x
    · exact isClosed_values_in_closed_set (range (f₀ : X → ℝ))
        (isCompact_range f₀.continuous).isClosed
  apply Subset.antisymm
  · rintro c ⟨x, rfl⟩
    exact hforward hg x
  · intro c hc
    have hattained : closure (finitePolarizationOrbit D f₀) ⊆
        {h : C(X, ℝ) | ∃ x : X, h x = c} := by
      apply closure_minimal
      · intro h hh
        have hc' : c ∈ range (h : X → ℝ) := by
          rw [finitePolarizationOrbit_range_eq D f₀ h hh]
          exact hc
        exact hc'
      · exact isClosed_attains_value c
    exact hattained hg

theorem closure_finiteOrbit_nonnegative (D : I → PolarizationDatum X)
    (f₀ g : C(X, ℝ)) (hg : g ∈ closure (finitePolarizationOrbit D f₀))
    (hf₀ : ∀ x, 0 ≤ f₀ x) : ∀ x, 0 ≤ g x := by
  intro x
  have hx : g x ∈ range (f₀ : X → ℝ) := by
    rw [← closure_finitePolarizationOrbit_range_eq D f₀ g hg]
    exact mem_range_self x
  rcases hx with ⟨y, hy⟩
  rw [← hy]
  exact hf₀ y

/-- Attained zero is retained by compactness even when its measure is zero. -/
theorem closure_finiteOrbit_attained_zero (D : I → PolarizationDatum X)
    (f₀ g : C(X, ℝ)) (hg : g ∈ closure (finitePolarizationOrbit D f₀))
    (hf₀ : ∃ x, f₀ x = 0) : ∃ x, g x = 0 := by
  have hzero : (0 : ℝ) ∈ range (f₀ : X → ℝ) := hf₀
  rw [← closure_finitePolarizationOrbit_range_eq D f₀ g hg] at hzero
  exact hzero

end CompactOrbitRanges

section ZeroCaps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (R : ℝ) [CompactSpace (RadiusSphere E R)]

/-- A nonempty zero set of a continuous nonnegative height-monotone function is
an exact closed lower pole cap. The threshold is an attained zero height, so
this includes a full cap, two-point spheres, zero pole and zero radius. -/
theorem zero_set_eq_attained_closed_cap (p : E) (g : C(RadiusSphere E R, ℝ))
    (hgnonneg : ∀ x, 0 ≤ g x) (hgheight : SphereHeightMonotone p R g)
    (hzero : ∃ x, g x = 0) :
    ∃ z : RadiusSphere E R, g z = 0 ∧
      {x | g x = 0} = {x | ⟪p, x.val⟫_ℝ ≤ ⟪p, z.val⟫_ℝ} := by
  let Z : Set (RadiusSphere E R) := {x | g x = 0}
  have hZclosed : IsClosed Z := isClosed_eq g.continuous continuous_const
  have hZcompact : IsCompact Z := hZclosed.isCompact
  have hZne : Z.Nonempty := hzero
  have hh : Continuous (fun x : RadiusSphere E R => ⟪p, x.val⟫_ℝ) :=
    continuous_const.inner continuous_subtype_val
  obtain ⟨z, hz, hzmax⟩ := hZcompact.exists_isMaxOn hZne hh.continuousOn
  refine ⟨z, hz, ?_⟩
  ext x
  constructor
  · intro hx
    exact hzmax hx
  · intro hx
    have hle : g x ≤ g z := hgheight z x hx
    exact le_antisymm (by simpa only [show g z = 0 from hz] using hle) (hgnonneg x)

omit [InnerProductSpace ℝ E] [CompactSpace (RadiusSphere E R)] in
/-- Separate empty-zero alternative; no artificial finite cap threshold is
asserted when the zero set is empty. Valid also on an empty sphere. -/
theorem zero_set_empty_iff_strictly_positive (g : C(RadiusSphere E R, ℝ))
    (hgnonneg : ∀ x, 0 ≤ g x) :
    {x | g x = 0} = ∅ ↔ ∀ x, 0 < g x := by
  constructor
  · intro hempty x
    have hne : g x ≠ 0 := by
      intro hx
      have : x ∈ ({y | g y = 0} : Set (RadiusSphere E R)) := hx
      rw [hempty] at this
      exact this
    exact lt_of_le_of_ne (hgnonneg x) (Ne.symm hne)
  · intro hpos
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (ne_of_gt (hpos x)) hx

/-- Actual finite-dimensional norm sphere: the retained instance proves
compactness for every natural dimension and every real radius. -/
theorem euclidean_zero_set_eq_closed_cap (n : ℕ) (p : Euclidean n) (R : ℝ)
    (g : C(RadiusSphere (Euclidean n) R, ℝ))
    (hgnonneg : ∀ x, 0 ≤ g x) (hgheight : SphereHeightMonotone p R g)
    (hzero : ∃ x, g x = 0) :
    ∃ a : ℝ, {x | g x = 0} = {x | ⟪p, x.val⟫_ℝ ≤ a} := by
  obtain ⟨z, hz, hcap⟩ := zero_set_eq_attained_closed_cap R p g hgnonneg hgheight hzero
  exact ⟨⟪p, z.val⟫_ℝ, hcap⟩

end ZeroCaps

section WitnessNeighborhoods
variable {X : Type*} [MetricSpace X]

/-- A genuine witness-based neighborhood inclusion, with no compactness,
nonnegativity or nonnegative-radius premise needed for this implication. -/
theorem lipschitz_one_zero_neighborhood_subset_sublevel (g : X → ℝ)
    (hg : LipschitzWith 1 g) (t : ℝ) :
    closedRadiusNeighborhood {x | g x = 0} t ⊆ {x | g x ≤ t} := by
  rintro x ⟨y, hy, hxy⟩
  change g y = 0 at hy
  have hle := hg.le_add_mul x y
  have hgdist : g x ≤ dist x y := by
    simpa only [hy, NNReal.coe_one, one_mul, zero_add] using hle
  exact hgdist.trans hxy

/-- Actual compact-set distance function. Nonemptiness is kept explicit in
later zero-set/equality claims because infDist to the empty set is zero. -/
def compactSetDistance (A : Set X) : C(X, ℝ) :=
  ⟨fun x => infDist x A, continuous_infDist_pt A⟩

theorem compactSetDistance_lipschitz (A : Set X) :
    LipschitzWith 1 (compactSetDistance A) := lipschitz_infDist_pt A

theorem compactSetDistance_nonnegative (A : Set X) :
    ∀ x, 0 ≤ compactSetDistance A x := fun _ => infDist_nonneg

theorem compactSetDistance_zero_set (A : Set X) (hA : IsCompact A) (hne : A.Nonempty) :
    {x | compactSetDistance A x = 0} = A := by
  ext x
  exact (hA.isClosed.mem_iff_infDist_zero hne).symm

/-- Compactness provides an actual closest point, so equality holds for every
real radius, including zero and negative radii. -/
theorem compact_witnessedNeighborhood_eq_infDist_sublevel (A : Set X)
    (hA : IsCompact A) (hne : A.Nonempty) (t : ℝ) :
    closedRadiusNeighborhood A t = {x | compactSetDistance A x ≤ t} := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (infDist_le_dist_of_mem hy).trans hxy
  · intro hx
    obtain ⟨y, hy, hdist⟩ := hA.exists_infDist_eq_dist hne x
    exact ⟨y, hy, hdist.symm.trans_le hx⟩

end WitnessNeighborhoods

section CanonicalZeroCapProfile

/-- A precise compact-sphere profile handoff: nonnegativity and an attained
zero are inherited by the independent range argument, while exact law is
inherited by the compiled law argument. This does not assert cap-minimality. -/
theorem exists_canonical_zero_cap_profile {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) (hp : p ≠ 0)
    (f₀ : C(RadiusSphere (Euclidean n) 1, ℝ)) (hfL : LipschitzWith 1 f₀)
    (hfnonneg : ∀ x, 0 ≤ f₀ x) (hfzero : ∃ x, f₀ x = 0) :
    ∃ g : C(RadiusSphere (Euclidean n) 1, ℝ),
      g ∈ closure (finitePolarizationOrbit (euclideanPoleData n 1 p) f₀) ∧
      LipschitzWith 1 g ∧ (∀ x, 0 ≤ g x) ∧ SphereHeightMonotone p 1 g ∧
      range (g : RadiusSphere (Euclidean n) 1 → ℝ) = range (f₀ : RadiusSphere (Euclidean n) 1 → ℝ) ∧
      Measure.map (g : RadiusSphere (Euclidean n) 1 → ℝ) (unitArea n) =
        Measure.map (f₀ : RadiusSphere (Euclidean n) 1 → ℝ) (unitArea n) ∧
      ∃ z : RadiusSphere (Euclidean n) 1, g z = 0 ∧
        {x | g x = 0} = {x | ⟪p, x.val⟫_ℝ ≤ ⟪p, z.val⟫_ℝ} ∧
        ∀ t : ℝ, closedRadiusNeighborhood {x | g x = 0} t ⊆ {x | g x ≤ t} := by
  obtain ⟨g, hg, hgL, hheight, hfibers, hlaw, hmax⟩ :=
    exists_canonical_equidistributed_height_profile hn p hp f₀ hfL
  have hnonneg := closure_finiteOrbit_nonnegative (euclideanPoleData n 1 p) f₀ g hg hfnonneg
  have hzero := closure_finiteOrbit_attained_zero (euclideanPoleData n 1 p) f₀ g hg hfzero
  obtain ⟨z, hz, hcap⟩ := zero_set_eq_attained_closed_cap 1 p g hnonneg hheight hzero
  exact ⟨g, hg, hgL, hnonneg, hheight,
    closure_finitePolarizationOrbit_range_eq (euclideanPoleData n 1 p) f₀ g hg,
    hlaw, z, hz, hcap, lipschitz_one_zero_neighborhood_subset_sublevel g hgL⟩

end CanonicalZeroCapProfile
end NumStability.HDP.Metric.Sphere.CapRearrangement

/-! Compact-set cap minimization assembled from the proved rearrangement data. -/
namespace NumStability.HDP.Metric.Sphere.Isoperimetry
open Set MeasureTheory
open scoped InnerProductSpace NNReal
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.CapRearrangement

set_option linter.dupNamespace false in
/-- The unit sphere of `ℝⁿ`. -/
abbrev Sphere (n : ℕ) := RadiusSphere (Euclidean n) 1

theorem compact_cap_minimizer_nonempty {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) (hp : p ≠ 0) (A : Set (Sphere n))
    (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ a : ℝ,
      unitArea n {x : Sphere n | ⟪p,x.val⟫_ℝ ≤ a} = unitArea n A ∧
      ∀ t : ℝ,
        unitArea n (closedRadiusNeighborhood {x : Sphere n | ⟪p,x.val⟫_ℝ ≤ a} t) ≤
        unitArea n (closedRadiusNeighborhood A t) := by
  let f₀ := compactSetDistance A
  have hzero : ∃ x, f₀ x = 0 := by
    have heq := compactSetDistance_zero_set A hA hne
    obtain ⟨x,hx⟩ := hne
    refine ⟨x,?_⟩
    have hm : x ∈ {y | compactSetDistance A y = 0} := by rw [heq]; exact hx
    exact hm
  obtain ⟨g,hg,hgL,hgnonneg,hheight,hrange,hlaw,z,hz,hcap,hsub⟩ :=
    exists_canonical_zero_cap_profile hn p hp f₀ (compactSetDistance_lipschitz A)
      (compactSetDistance_nonnegative A) hzero
  let μ := unitArea n
  have hevents (S : Set ℝ) (hS : MeasurableSet S) : μ (g ⁻¹' S) = μ (f₀ ⁻¹' S) := by
    calc
      μ (g ⁻¹' S) = (Measure.map g μ) S := (Measure.map_apply g.continuous.measurable hS).symm
      _ = (Measure.map f₀ μ) S := congrArg (fun ν : Measure ℝ => ν S) hlaw
      _ = μ (f₀ ⁻¹' S) := Measure.map_apply f₀.continuous.measurable hS
  have hmass : μ {x | g x = 0} = μ A := by
    calc
      μ {x | g x = 0} = μ {x | f₀ x = 0} := by
        simpa [Set.preimage] using hevents {0} (measurableSet_singleton 0)
      _ = μ A := congrArg (fun S : Set (Sphere n) => μ S) (compactSetDistance_zero_set A hA hne)
  refine ⟨⟪p,z.val⟫_ℝ,?_,?_⟩
  · rw [← hcap]
    exact hmass
  · intro t
    rw [← hcap]
    calc
      μ (closedRadiusNeighborhood {x | g x = 0} t) ≤ μ {x | g x ≤ t} := measure_mono (hsub t)
      _ = μ {x | f₀ x ≤ t} := by
        simpa [Set.preimage] using hevents (Iic t) measurableSet_Iic
      _ = μ (closedRadiusNeighborhood A t) := by
        rw [compact_witnessedNeighborhood_eq_infDist_sublevel A hA hne t]

theorem empty_lower_cap (n : ℕ) (p : Euclidean n) :
    {x : Sphere n | ⟪p,x.val⟫_ℝ ≤ -‖p‖-1} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  change ⟪p,x.val⟫_ℝ ≤ -‖p‖-1 at hx
  have h := abs_real_inner_le_norm p x.val
  rw [x.property,mul_one] at h
  have hl := (abs_le.mp h).1
  linarith

/-- A proved compact-set version, including the empty set with an empty cap.
It does not assert the full source theorem for arbitrary measurable sets. -/
theorem compact_cap_minimizer {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) (hp : p ≠ 0) (A : Set (Sphere n)) (hA : IsCompact A) :
    ∃ a : ℝ,
      unitArea n {x : Sphere n | ⟪p,x.val⟫_ℝ ≤ a} = unitArea n A ∧
      ∀ t : ℝ,
        unitArea n (closedRadiusNeighborhood {x : Sphere n | ⟪p,x.val⟫_ℝ ≤ a} t) ≤
        unitArea n (closedRadiusNeighborhood A t) := by
  by_cases hne : A.Nonempty
  · exact compact_cap_minimizer_nonempty hn p hp A hA hne
  · have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨-‖p‖-1,?_,?_⟩
    · rw [empty_lower_cap,he]
    · intro t
      rw [empty_lower_cap,he]

end NumStability.HDP.Metric.Sphere.Isoperimetry
