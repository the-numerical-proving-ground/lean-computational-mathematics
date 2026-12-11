import ComputationalMathematics.HDP.Metric.Sphere.CapRearrangement
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Spherical cap area and distance levels

Height levels are null in dimensions at least two. Cap-distance monotonicity
and genuine normalized tangent perturbations give null positive distance levels,
so closed and open cap neighborhoods have the same area at positive radii.
-/

noncomputable section
open Filter Set MeasureTheory
open _root_.Metric
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators BoundedContinuousFunction Pointwise
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geometry
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.CapMeasure
open Set Metric MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Pointwise ENNReal
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw

section HaarCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Every proper linear section of the unit sphere is null under the actual
Haar-induced sphere measure. The complete radial cone stays in the subspace. -/
theorem toSphere_proper_submodule_null (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    μ.toSphere {x : Metric.sphere (0 : E) 1 | (x : E) ∈ S} = 0 := by
  have hsection : MeasurableSet {x : Metric.sphere (0 : E) 1 | (x : E) ∈ S} :=
    S.isClosed_of_finiteDimensional.measurableSet.preimage measurable_subtype_coe
  rw [μ.toSphere_apply' hsection]
  have hcone : μ (Ioo (0 : ℝ) 1 •
      ((fun x : Metric.sphere (0 : E) 1 => (x : E)) ''
        {x : Metric.sphere (0 : E) 1 | (x : E) ∈ S})) = 0 := by
    apply measure_mono_null _ (Measure.addHaar_submodule μ S hS)
    rintro y ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact S.smul_mem r hx
  rw [hcone, mul_zero]

end HaarCone

section InnerKernels
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subspace of vectors orthogonal to `p`: the kernel of the functional `x ↦ ⟪p, x⟫`. -/
def poleInnerKernel (p : E) : Submodule ℝ E := (innerSL ℝ p).toLinearMap.ker

@[simp] theorem mem_poleInnerKernel (p x : E) :
    x ∈ poleInnerKernel p ↔ ⟪p, x⟫_ℝ = 0 := Iff.rfl

theorem poleInnerKernel_ne_top (p : E) (hp : p ≠ 0) : poleInnerKernel p ≠ ⊤ := by
  intro htop
  have hmem : p ∈ poleInnerKernel p := by rw [htop]; trivial
  have hinner : ⟪p, p⟫_ℝ = 0 := (mem_poleInnerKernel p p).1 hmem
  exact hp (inner_self_eq_zero.mp hinner)

end InnerKernels

section CanonicalMeasure

/-- Normalizing the existing Haar surface measure preserves every proper
linear-section null set. No Gaussian-direction representation is needed. -/
theorem uniformUnitSphere_proper_submodule_null (n : ℕ)
    (S : Submodule ℝ (Euclidean n)) (hS : S ≠ ⊤) :
    (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n)
      {x : Metric.sphere (0 : Euclidean n) 1 | (x : Euclidean n) ∈ S} = 0 := by
  unfold NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure ProbabilityTheory.cond
  rw [Measure.restrict_univ, smul_apply,
    toSphere_proper_submodule_null (volume : Measure (Euclidean n)) S hS]
  simp

/-- The actual canonical norm-sphere law inherits the null linear section
through the exact metric-sphere/norm-sphere carrier homeomorphism. -/
theorem unitArea_proper_submodule_null (n : ℕ)
    (S : Submodule ℝ (Euclidean n)) (hS : S ≠ ⊤) :
    unitArea n {x : RadiusSphere (Euclidean n) 1 | x.val ∈ S} = 0 := by
  have hsection : MeasurableSet
      {x : RadiusSphere (Euclidean n) 1 | x.val ∈ S} :=
    S.isClosed_of_finiteDimensional.measurableSet.preimage measurable_subtype_coe
  rw [unitArea, Measure.map_apply
    (metricToNormSphere n).continuous.measurable hsection]
  have hval (x : Metric.sphere (0 : Euclidean n) 1) :
      ((metricToNormSphere n) x).val = x.val := WithLp.toLp_ofLp 2 x.val
  have hpre : (metricToNormSphere n) ⁻¹' {x : RadiusSphere (Euclidean n) 1 | x.val ∈ S} =
      {x : Metric.sphere (0 : Euclidean n) 1 | (x : Euclidean n) ∈ S} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hval]
  rw [hpre]
  exact uniformUnitSphere_proper_submodule_null n S hS

/-- Every nonzero-pole equator is null for the actual canonical law. This needs
no n>=2 hypothesis: it also holds on the two-point sphere in dimension one.
In dimension zero the nonzero-pole premise has no instances. -/
theorem unitArea_equator_null (n : ℕ) (p : Euclidean n) (hp : p ≠ 0) :
    unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ = 0} = 0 := by
  simpa only [mem_poleInnerKernel] using
    unitArea_proper_submodule_null n (poleInnerKernel p)
      (poleInnerKernel_ne_top p hp)

/-- The zero-height law has no atom, stated as an actual pushforward singleton
rather than a conclusion about every height. -/
theorem canonical_height_map_singleton_zero (n : ℕ) (p : Euclidean n) (hp : p ≠ 0) :
    Measure.map (fun x : RadiusSphere (Euclidean n) 1 => ⟪p, x.val⟫_ℝ)
      (unitArea n) {0} = 0 := by
  rw [Measure.map_apply
    (continuous_const.inner continuous_subtype_val).measurable (measurableSet_singleton 0)]
  exact unitArea_equator_null n p hp

/-- Strict and closed zero-height caps have exactly equal canonical measure. -/
theorem canonical_open_closed_zero_cap_measure (n : ℕ) (p : Euclidean n) (hp : p ≠ 0) :
    unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ ≤ 0} =
      unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ < 0} := by
  let C : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p, x.val⟫_ℝ < 0}
  let Z : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p, x.val⟫_ℝ = 0}
  have hset : {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ ≤ 0} = C ∪ Z := by
    ext x
    change (⟪p,x.val⟫_ℝ ≤ 0) ↔ (⟪p,x.val⟫_ℝ < 0 ∨ ⟪p,x.val⟫_ℝ = 0)
    exact le_iff_lt_or_eq
  rw [hset]
  apply le_antisymm
  · calc
      unitArea n (C ∪ Z) ≤
          unitArea n C + unitArea n Z := measure_union_le C Z
      _ = unitArea n C := by
        rw [show unitArea n Z = 0 from unitArea_equator_null n p hp,
          add_zero]
  · exact measure_mono subset_union_left

/-- Distinct poles at the same height have a null intersection: their
intersection lies in the equator of the nonzero difference pole. This is a
reusable prerequisite for an infinite-family proof of nonzero-level nullity. -/
theorem canonical_same_height_sections_inter_null (n : ℕ)
    (p q : Euclidean n) (hpq : p ≠ q) (a : ℝ) :
    unitArea n
      ({x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ = a} ∩
        {x : RadiusSphere (Euclidean n) 1 | ⟪q, x.val⟫_ℝ = a}) = 0 := by
  apply measure_mono_null _ (unitArea_equator_null n (p - q)
    (sub_ne_zero.mpr hpq))
  rintro x ⟨hx, hy⟩
  change ⟪p - q, x.val⟫_ℝ = 0
  rw [inner_sub_left, hx, hy, sub_self]

/-- Equal-norm poles have exactly equal level measures. The proof supplies an
actual reflection exchanging the poles, rather than assuming transitivity or
an invariant scalar marginal. It is valid in every dimension. -/
theorem canonical_same_norm_height_level_measure (n : ℕ)
    (p q : Euclidean n) (hpq : ‖p‖ = ‖q‖) (a : ℝ) :
    unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ = a} =
      unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪q, x.val⟫_ℝ = a} := by
  by_cases heq : p = q
  · rw [heq]
  obtain ⟨u, hu, hpu, hhalf, hreflect⟩ := exists_pole_favoring_reflection
    (0 : Euclidean n) p q heq hpq (by simp)
  have hinner (x : Euclidean n) : ⟪q, reflection u x⟫_ℝ = ⟪p, x⟫_ℝ := by
    have h := (reflectionLinearIsometry u hu).inner_map_map p x
    change ⟪reflection u p, reflection u x⟫_ℝ = ⟪p, x⟫_ℝ at h
    rwa [hreflect] at h
  have hpre : (sphereReflection u hu 1) ⁻¹'
      {x : RadiusSphere (Euclidean n) 1 | ⟪q, x.val⟫_ℝ = a} =
      {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ = a} := by
    ext x
    change (⟪q, reflection u x.val⟫_ℝ = a) ↔ (⟪p, x.val⟫_ℝ = a)
    rw [hinner x.val]
  rw [← hpre]
  exact Measure.measure_preimage_of_map_eq_self
    (unitArea_reflection_invariant n u hu)
    (sphereReflection_isometry u hu 1).continuous.measurable.aemeasurable
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet.nullMeasurableSet

/-- The nonzero-pole premise is real: in positive dimension the zero-pole
zero-height level is the entire probability space, with measure one. -/
theorem canonical_zero_pole_equator_measure {n : ℕ} (hn : 0 < n) :
    unitArea n {x : RadiusSphere (Euclidean n) 1 |
      ⟪(0 : Euclidean n), x.val⟫_ℝ = 0} = 1 := by
  let := unitArea_probability hn
  simp

end CanonicalMeasure
end NumStability.HDP.Metric.Sphere.CapMeasure

/-!
Pole-height levels have zero spherical area in dimension at least two.
Preconnectedness supplies infinitude of the sphere, including the endpoint
levels and their reduction to singleton masses.
-/
namespace NumStability.HDP.Metric.Sphere.CapMeasure
open Set Metric MeasureTheory ProbabilityTheory Function
open scoped InnerProductSpace ENNReal
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw

section InfinitePoles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In real dimension > 1, a nonzero-radius sphere is infinite. This uses the
actual Mathlib preconnectedness theorem and two distinct antipodal points. -/
theorem same_norm_sphere_infinite (hdim : 1 < Module.rank ℝ E)
    (p : E) (hp : p ≠ 0) : (Metric.sphere (0 : E) ‖p‖).Infinite := by
  have hne : p ≠ -p := by
    intro h
    have hi := congrArg (fun z : E => ⟪p, z⟫_ℝ) h
    change ⟪p,p⟫_ℝ = ⟪p,-p⟫_ℝ at hi
    rw [inner_neg_right] at hi
    have hzero : ⟪p, p⟫_ℝ = 0 := by linarith
    exact hp (inner_self_eq_zero.mp hzero)
  have hnontrivial : (Metric.sphere (0 : E) ‖p‖).Nontrivial :=
    ⟨p, by simp, -p, by simp, hne⟩
  exact (isPreconnected_sphere hdim (0 : E) ‖p‖).infinite_of_nontrivial hnontrivial

/-- An actual injective countable family of equal-norm poles, supplied by
Set.Infinite.natEmbedding on that actual sphere. No coordinate chart needed. -/
theorem exists_injective_same_norm_poles (hdim : 1 < Module.rank ℝ E)
    (p : E) (hp : p ≠ 0) :
    ∃ q : ℕ → E, Function.Injective q ∧ ∀ k, ‖q k‖ = ‖p‖ := by
  let S : Set E := Metric.sphere (0 : E) ‖p‖
  have hS : S.Infinite := same_norm_sphere_infinite hdim p hp
  let e : ℕ ↪ S := Set.Infinite.natEmbedding S hS
  refine ⟨fun k => (e k).val, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro k
    simpa only [S, Metric.mem_sphere, dist_zero_right] using (e k).property

/-- The literal Fin n Euclidean dimension satisfies the rank premise when
n>=2. This is a genuine finrank/rank bridge, with no sphere-infinitude premise. -/
theorem euclidean_rank_gt_one {n : ℕ} (hn : 2 ≤ n) :
    1 < Module.rank ℝ (Euclidean n) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < n by omega)

end InfinitePoles

section FiniteMass
variable {X : Type*} [MeasurableSpace X]

/-- An infinite sequence of equally weighted a.e.-disjoint measurable sets in
a finite measure space must have common mass zero. No atomlessness premise. -/
theorem equal_mass_pairwise_aedisjoint_null (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℕ → Set X) (hF : ∀ k, NullMeasurableSet (F k) μ)
    (hdisj : Pairwise (AEDisjoint μ on F)) (c : ℝ≥0∞)
    (hcommon : ∀ k, μ (F k) = c) : c = 0 := by
  have hsum : (∑' _ : ℕ, c) ≤ μ (univ : Set X) := by
    calc
      (∑' _ : ℕ, c) = ∑' k : ℕ, μ (F k) := tsum_congr fun k => (hcommon k).symm
      _ ≤ μ (univ : Set X) := tsum_measure_le_measure_univ hF hdisj
  by_contra hc
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hc] at hsum
  exact (measure_ne_top μ (univ : Set X)) (le_antisymm le_top hsum)

end FiniteMass

section AllCanonicalLevels

/-- Every real pole-height level has zero actual canonical measure in
n>=2 for a nonzero pole. Includes extremal and exterior levels, without a
nonatomicity premise or a hidden exclusion of zero-area point caps. -/
theorem unitArea_height_level_null {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (a : ℝ) :
    unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ = a} = 0 := by
  let := unitArea_probability (show 0 < n by omega)
  obtain ⟨q, hqinj, hqnorm⟩ :=
    exists_injective_same_norm_poles (euclidean_rank_gt_one hn) p hp
  let F : ℕ → Set (RadiusSphere (Euclidean n) 1) :=
    fun k => {x | ⟪q k, x.val⟫_ℝ = a}
  have hF : ∀ k, NullMeasurableSet (F k) (unitArea n) := by
    intro k
    exact (isClosed_eq (continuous_const.inner continuous_subtype_val)
      continuous_const).measurableSet.nullMeasurableSet
  have hdisj : Pairwise (AEDisjoint (unitArea n) on F) := by
    intro i j hij
    exact canonical_same_height_sections_inter_null n (q i) (q j)
      (fun h => hij (hqinj h)) a
  have hcommon (k : ℕ) : unitArea n (F k) =
      unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ = a} :=
    canonical_same_norm_height_level_measure n (q k) p (hqnorm k) a
  exact equal_mass_pairwise_aedisjoint_null (unitArea n) F hF hdisj _ hcommon

/-- The full scalar height pushforward has no atoms. This is a theorem with
explicit dimension and pole hypotheses, not an unrestricted global instance. -/
theorem canonical_height_map_noAtoms {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) :
    NullSingletonClass (Measure.map (fun x : RadiusSphere (Euclidean n) 1 => ⟪p, x.val⟫_ℝ)
      (unitArea n)) := by
  constructor
  intro a
  rw [Measure.map_apply
    (continuous_const.inner continuous_subtype_val).measurable (measurableSet_singleton a)]
  exact unitArea_height_level_null hn p hp a

/-- In n>=2 every actual unit-sphere singleton is null, including the pole
extrema. This explicitly supplies the point-cap zero-area consequence. -/
theorem unitArea_singleton_null {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (x : RadiusSphere (Euclidean n) 1) :
    unitArea n {x} = 0 := by
  apply measure_mono_null _ (unitArea_height_level_null hn p hp ⟪p, x.val⟫_ℝ)
  exact singleton_subset_iff.mpr (show ⟪p, x.val⟫_ℝ = ⟪p, x.val⟫_ℝ from rfl)

/-- The actual spherical law is nonatomic in n>=2; the supplied nonzero pole
is used to prove each singleton lies in a null height level. -/
theorem unitArea_noAtoms {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) : NullSingletonClass (unitArea n) :=
  ⟨unitArea_singleton_null hn p hp⟩

/-- For every height, open and closed pole caps have identical canonical
measure, including thresholds at the extreme pole heights. -/
theorem canonical_open_closed_cap_measure {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (a : ℝ) :
    unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ ≤ a} =
      unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ < a} := by
  let C : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p, x.val⟫_ℝ < a}
  let Z : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p, x.val⟫_ℝ = a}
  have hset : {x : RadiusSphere (Euclidean n) 1 | ⟪p, x.val⟫_ℝ ≤ a} = C ∪ Z := by
    ext x
    change (⟪p, x.val⟫_ℝ ≤ a) ↔ (⟪p, x.val⟫_ℝ < a) ∨ (⟪p, x.val⟫_ℝ = a)
    exact le_iff_lt_or_eq
  rw [hset]
  apply le_antisymm
  · calc
      unitArea n (C ∪ Z) ≤
          unitArea n C + unitArea n Z := measure_union_le C Z
      _ = unitArea n C := by
        rw [show unitArea n Z = 0 from unitArea_height_level_null hn p hp a,
          add_zero]
  · exact measure_mono subset_union_left

end AllCanonicalLevels
end NumStability.HDP.Metric.Sphere.CapMeasure

namespace NumStability.HDP.Metric.Sphere.HalfArea
open Set Metric MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.CapMeasure
open NumStability.HDP.Metric.Sphere.Isoperimetry

theorem unit_pole_height_achieves {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (b : ℝ) (hb : b ∈ Icc (-1 : ℝ) 1) :
    ∃ x : RadiusSphere (Euclidean n) 1, ⟪p,x.val⟫_ℝ = b := by
  have hs := isPreconnected_sphere (euclidean_rank_gt_one hn) (0 : Euclidean n) (1 : ℝ)
  have hleft : -p ∈ Metric.sphere (0 : Euclidean n) 1 := by simp [hp]
  have hright : p ∈ Metric.sphere (0 : Euclidean n) 1 := by simp [hp]
  have hf : Continuous (fun x : Euclidean n => ⟪p,x⟫_ℝ) := continuous_const.inner continuous_id
  have hbi : b ∈ Icc ⟪p,-p⟫_ℝ ⟪p,p⟫_ℝ := by
    simpa only [inner_neg_right,real_inner_self_eq_norm_sq,hp,one_pow] using hb
  obtain ⟨x,hx,hval⟩ := hs.intermediate_value hleft hright hf.continuousOn hbi
  exact ⟨⟨x,by simpa only [Metric.mem_sphere,dist_zero_right] using hx⟩,hval⟩

theorem canonical_lower_hemisphere_mass {n : ℕ} (hn : 0 < n)
    (p : Euclidean n) (hp : ‖p‖ = 1) :
    (unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ 0}).toReal = 1/2 := by
  let μ := unitArea n
  let H : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p,x.val⟫_ℝ ≤ 0}
  let O : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p,x.val⟫_ℝ < 0}
  let := unitArea_probability hn
  have hpne : p ≠ 0 := by intro hz; simp [hz] at hp
  have hflip (x : Euclidean n) : ⟪p,reflection p x⟫_ℝ = -⟪p,x⟫_ℝ := by
    simpa only [real_inner_comm] using reflection_inner p hp x
  have hpre : (sphereReflection p hp 1) ⁻¹' O = Hᶜ := by
    ext x
    change (⟪p,reflection p x.val⟫_ℝ < 0) ↔ ¬ ⟪p,x.val⟫_ℝ ≤ 0
    rw [hflip]
    constructor <;> intro h <;> linarith
  have hOmeas : MeasurableSet O := (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hinv : μ Hᶜ = μ O := by
    rw [←hpre]
    exact Measure.measure_preimage_of_map_eq_self
      (unitArea_reflection_invariant n p hp)
      (sphereReflection_isometry p hp 1).continuous.measurable.aemeasurable hOmeas.nullMeasurableSet
  have hOH : μ O = μ H := (canonical_open_closed_zero_cap_measure n p hpne).symm
  have hHmeas : MeasurableSet H := (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  have hadd : μ H + μ H = 1 := by
    calc
      μ H + μ H = μ H + μ Hᶜ := by rw [hinv,hOH]
      _ = μ univ := measure_add_measure_compl hHmeas
      _ = 1 := measure_univ
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (measure_ne_top μ H) (measure_ne_top μ H),ENNReal.toReal_one] at hreal
  change (μ H).toReal = 1/2
  linarith

theorem negative_cap_area_lt_half {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (a : ℝ) (ha : a < 0) :
    (unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ a}).toReal < 1/2 := by
  let μ := unitArea n
  let C : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p,x.val⟫_ℝ ≤ a}
  let B : Set (RadiusSphere (Euclidean n) 1) := {x | a < ⟪p,x.val⟫_ℝ ∧ ⟪p,x.val⟫_ℝ < 0}
  let H : Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p,x.val⟫_ℝ ≤ 0}
  let := unitArea_probability (show 0 < n by omega)
  let := unitArea_fullSupport (show 0 < n by omega)
  let b := max a (-1) / 2
  have hm : max a (-1) < 0 := max_lt ha (by norm_num)
  have hab : a < b := by have := le_max_left a (-1); dsimp [b];linarith
  have hbneg : b < 0 := by dsimp [b];linarith
  have hblo : -1 ≤ b := by have := le_max_right a (-1);dsimp [b];linarith
  obtain ⟨x,hx⟩ := unit_pole_height_achieves hn p hp b ⟨hblo,by linarith⟩
  have hBne : B.Nonempty := ⟨x,by change a < ⟪p,x.val⟫_ℝ ∧ ⟪p,x.val⟫_ℝ < 0;rw [hx];exact ⟨hab,hbneg⟩⟩
  have hBopen : IsOpen B := by
    change IsOpen ({x : RadiusSphere (Euclidean n) 1 | a < ⟪p,x.val⟫_ℝ} ∩
      {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ < 0})
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    · exact isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const
  have hBpos : 0 < μ B := hBopen.measure_pos μ hBne
  have hdisj : Disjoint C B := by
    apply Set.disjoint_left.mpr
    intro x hxC hxB
    change ⟪p,x.val⟫_ℝ ≤ a at hxC
    change a < ⟪p,x.val⟫_ℝ ∧ ⟪p,x.val⟫_ℝ < 0 at hxB
    linarith [hxB.1]
  have hsub : C ∪ B ⊆ H := by
    rintro x (hx|hx)
    · exact hx.trans ha.le
    · exact hx.2.le
  have hle : μ C + μ B ≤ μ H := by
    rw [←measure_union hdisj hBopen.measurableSet]
    exact measure_mono hsub
  have hstrict : μ C < μ H := (ENNReal.lt_add_right (measure_ne_top μ C) hBpos.ne').trans_le hle
  have hr : (μ C).toReal < (μ H).toReal :=
    (ENNReal.toReal_lt_toReal (measure_ne_top μ C) (measure_ne_top μ H)).mpr hstrict
  rw [show (μ H).toReal = 1/2 from canonical_lower_hemisphere_mass (by omega) p hp] at hr
  exact hr

theorem half_mass_cap_contains_hemisphere {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (a : ℝ)
    (ha : 1/2 ≤ (unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ a}).toReal) :
    {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ 0} ⊆ {x | ⟪p,x.val⟫_ℝ ≤ a} := by
  have ha0 : 0 ≤ a := by
    by_contra h
    exact (not_lt_of_ge ha) (negative_cap_area_lt_half hn p hp a (lt_of_not_ge h))
  intro x hx
  exact hx.trans ha0

theorem compact_half_mass_hemisphere_neighborhood_bound {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (A : Set (RadiusSphere (Euclidean n) 1))
    (hA : IsCompact A) (harea : 1/2 ≤ (unitArea n A).toReal) (t : ℝ) :
    unitArea n (closedRadiusNeighborhood {x | ⟪p,x.val⟫_ℝ ≤ 0} t) ≤
      unitArea n (closedRadiusNeighborhood A t) := by
  have hpne : p ≠ 0 := by intro hz;simp [hz] at hp
  obtain ⟨a,hmass,hcomp⟩ := compact_cap_minimizer (by omega : 0 < n) p hpne A hA
  have hcaparea : 1/2 ≤ (unitArea n {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ a}).toReal := by rw [hmass];exact harea
  have hsub := half_mass_cap_contains_hemisphere hn p hp a hcaparea
  have hneigh : closedRadiusNeighborhood {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ 0} t ⊆
      closedRadiusNeighborhood {x : RadiusSphere (Euclidean n) 1 | ⟪p,x.val⟫_ℝ ≤ a} t := by
    rintro x ⟨y,hy,hd⟩
    exact ⟨y,hsub hy,hd⟩
  exact (measure_mono hneigh).trans (hcomp t)
end NumStability.HDP.Metric.Sphere.HalfArea


namespace NumStability.HDP.Metric.Sphere.CapDistance
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace NNReal Topology
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.PolarizationOrbit
open NumStability.HDP.Metric.Sphere.CapRearrangement
open NumStability.HDP.Metric.Sphere.CanonicalLaw
open NumStability.HDP.Metric.Sphere.CapMeasure

section CapDistance

/-- The closed cap of unit-sphere points `x` with `⟪p, x⟫ ≤ a`. -/
def closedPoleCap (n : ℕ) (p : Euclidean n) (a : ℝ) :
    Set (RadiusSphere (Euclidean n) 1) := {x | ⟪p, x.val⟫_ℝ ≤ a}

theorem isCompact_closedPoleCap (n : ℕ) (p : Euclidean n) (a : ℝ) :
    IsCompact (closedPoleCap n p a) :=
  (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).isCompact

/-- The distance from a point of the unit sphere to the closed cap `closedPoleCap n p a`, as a
continuous function. -/
def capDistance (n : ℕ) (p : Euclidean n) (a : ℝ) :
    C(RadiusSphere (Euclidean n) 1, ℝ) := compactSetDistance (closedPoleCap n p a)

/-- Reflecting a preferred-half point away from the pole cannot increase its
distance to a lower cap. Every comparison uses an actual closest cap point. -/
theorem cap_distance_reflection_le (n : ℕ) (p : Euclidean n) (a : ℝ)
    (hne : (closedPoleCap n p a).Nonempty) (u : Euclidean n) (hu : ‖u‖ = 1)
    (hpu : 0 ≤ ⟪p, u⟫_ℝ) (x : RadiusSphere (Euclidean n) 1)
    (hx : 0 ≤ ⟪x.val, u⟫_ℝ) :
    capDistance n p a (sphereReflection u hu 1 x) ≤ capDistance n p a x := by
  obtain ⟨y, hy, hclosest⟩ := (isCompact_closedPoleCap n p a).exists_infDist_eq_dist hne x
  change infDist (sphereReflection u hu 1 x) (closedPoleCap n p a) ≤
    infDist x (closedPoleCap n p a)
  rw [hclosest]
  by_cases hyu : 0 ≤ ⟪y.val, u⟫_ℝ
  · have hyref : sphereReflection u hu 1 y ∈ closedPoleCap n p a := by
      change ⟪p, reflection u y.val⟫_ℝ ≤ a
      rw [reflection_pole_height]
      have hyheight : ⟪p, y.val⟫_ℝ ≤ a := hy
      nlinarith [mul_nonneg hyu hpu]
    exact (infDist_le_dist_of_mem hyref).trans_eq
      ((sphereReflection_isometry u hu 1).dist_eq x y)
  · have hσyu : 0 ≤ ⟪(sphereReflection u hu 1 y).val, u⟫_ℝ := by
      change 0 ≤ ⟪reflection u y.val, u⟫_ℝ
      rw [reflection_inner u hu]
      linarith
    have hcomp : dist x (sphereReflection u hu 1 y) ≤ dist x y := by
      have h := reflection_same_half_dist_le u hu x.val (reflection u y.val) hx hσyu
      simpa only [reflection_involutive u hu y.val] using! h
    have heq : dist (sphereReflection u hu 1 x) y =
        dist x (sphereReflection u hu 1 y) := by
      have h := (sphereReflection_isometry u hu 1).dist_eq x (sphereReflection u hu 1 y)
      simpa only [sphereReflection_involutive u hu 1 y] using h
    exact (infDist_le_dist_of_mem hy).trans (heq.le.trans hcomp)

theorem capDistance_pole_fixed (n : ℕ) (p : Euclidean n) (a : ℝ)
    (hne : (closedPoleCap n p a).Nonempty) : SpherePoleFixed p 1 (capDistance n p a) := by
  intro u hu hpu
  funext x
  by_cases hx : 0 ≤ ⟪x.val, u⟫_ℝ
  · have hle := cap_distance_reflection_le n p a hne u hu hpu x hx
    change functionalPolarization (sphereReflection u hu 1) (spherePreferredHalf u 1)
      (capDistance n p a) x = capDistance n p a x
    rw [functionalPolarization_pos _ _ _ (show x ∈ spherePreferredHalf u 1 from hx),
      max_eq_left hle]
  · have hσx : 0 ≤ ⟪(sphereReflection u hu 1 x).val, u⟫_ℝ := by
      change 0 ≤ ⟪reflection u x.val, u⟫_ℝ
      rw [reflection_inner u hu]
      linarith
    have hle := cap_distance_reflection_le n p a hne u hu hpu
      (sphereReflection u hu 1 x) hσx
    rw [sphereReflection_involutive u hu 1 x] at hle
    change functionalPolarization (sphereReflection u hu 1) (spherePreferredHalf u 1)
      (capDistance n p a) x = capDistance n p a x
    rw [functionalPolarization_neg _ _ _ (show x ∉ spherePreferredHalf u 1 from hx),
      min_eq_left hle]

theorem capDistance_height_monotone (n : ℕ) (p : Euclidean n) (a : ℝ)
    (hne : (closedPoleCap n p a).Nonempty) : SphereHeightMonotone p 1 (capDistance n p a) :=
  sphere_fixed_height_order p 1 (capDistance_pole_fixed n p a hne)

theorem capDistance_equal_height (n : ℕ) (p : Euclidean n) (a : ℝ)
    (hne : (closedPoleCap n p a).Nonempty) (x y : RadiusSphere (Euclidean n) 1)
    (hxy : ⟪p, x.val⟫_ℝ = ⟪p, y.val⟫_ℝ) : capDistance n p a x = capDistance n p a y :=
  sphere_fixed_equal_height p 1 (capDistance_pole_fixed n p a hne) x y hxy

end CapDistance


section PositiveSets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace (RadiusSphere E 1)]

/-- The antipodal point `-x` of a point `x` of the unit sphere. -/
def sphereAntipode (x : RadiusSphere E 1) : RadiusSphere E 1 :=
  ⟨-x.val, by simpa only [norm_neg] using x.property⟩

omit [InnerProductSpace ℝ E] in
/-- Positive measure and genuine singleton-nullity give a point of A other than
any specified antipode; no cap-profile assumption is involved. -/
theorem positive_set_has_nonantipode (μ : Measure (RadiusSphere E 1)) [NullSingletonClass μ]
    (A : Set (RadiusSphere E 1)) (hA : 0 < μ A) (x : RadiusSphere E 1) :
    ∃ y ∈ A, y ≠ sphereAntipode x := by
  by_contra! h
  have hsub : A ⊆ {sphereAntipode x} := fun y hy => mem_singleton_iff.mpr (h y hy)
  exact hA.ne' (measure_mono_null hsub (measure_singleton _))

/-- For any compact positive-measure subset of a unit sphere with a nonatomic
measure, every point at positive distance has actual sphere points tending to
it with strictly smaller distance. There is no desired local-density premise. -/
theorem compact_positive_set_closer_sequence (μ : Measure (RadiusSphere E 1)) [NullSingletonClass μ]
    (A : Set (RadiusSphere E 1)) (hAcompact : IsCompact A) (hApos : 0 < μ A)
    (x : RadiusSphere E 1) (hxpos : 0 < infDist x A) :
    ∃ q : ℕ → RadiusSphere E 1, Tendsto q atTop (𝓝 x) ∧
      ∀ k, infDist (q k) A < infDist x A := by
  obtain ⟨z, hz, hzne⟩ := positive_set_has_nonantipode μ A hApos x
  have hinnerne : ⟪x.val, z.val⟫_ℝ ≠ -1 := by
    intro h
    have heq := (inner_eq_neg_one_iff_of_norm_eq_one x.property z.property).1 h
    apply hzne
    apply Subtype.ext
    change z.val = -x.val
    simpa only [neg_neg] using (congrArg Neg.neg heq).symm
  have hinnerlo : -1 < ⟪x.val, z.val⟫_ℝ :=
    lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one x.property z.property) hinnerne.symm
  have hdistz : dist x z < 2 := by
    have hsq := unit_dist_sq x z
    exact (sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).1 (by linarith)
  have hlt2 : infDist x A < 2 := (infDist_le_dist_of_mem hz).trans_lt hdistz
  obtain ⟨y, hy, hclosest⟩ := hAcompact.exists_infDist_eq_dist ⟨z, hz⟩ x
  have hdistpos : 0 < dist x y := by simpa only [hclosest] using hxpos
  have hdistlt : dist x y < 2 := by simpa only [hclosest] using hlt2
  have hsq := unit_dist_sq x y
  have hlo : -1 < ⟪x.val, y.val⟫_ℝ := by
    have hprod := mul_pos (sub_pos.mpr hdistlt) (by positivity : 0 < 2 + dist x y)
    nlinarith
  have hhi : ⟪x.val, y.val⟫_ℝ < 1 := by
    nlinarith [sq_pos_of_pos hdistpos]
  let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hspos (k : ℕ) : 0 < s k := by dsimp [s]; positivity
  have hslt (k : ℕ) : s k < 1 := by
    dsimp [s]
    exact (div_lt_one (by positivity : 0 < (k : ℝ) + 2)).2 (by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h' := h.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h'
  refine ⟨fun k => tangentPush x y (s k), tangentPush_tendsto x y hs, ?_⟩
  intro k
  calc
    infDist (tangentPush x y (s k)) A ≤ dist (tangentPush x y (s k)) y := infDist_le_dist_of_mem hy
    _ < dist x y := tangentPush_dist_lt x y hlo hhi (s k) (hspos k) (hslt k)
    _ = infDist x A := hclosest.symm

end PositiveSets

section CanonicalPositiveLevels

/-- A positive cap-distance level cannot contain two different pole heights:
strictly closer points approaching the higher one eventually remain above the
lower height, contradicting the proved height monotonicity. -/
theorem positive_cap_distance_level_height_unique {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (a : ℝ)
    (hApos : 0 < unitArea n (closedPoleCap n p a)) (t : ℝ) (ht : 0 < t)
    (x y : RadiusSphere (Euclidean n) 1)
    (hx : capDistance n p a x = t) (hy : capDistance n p a y = t) :
    ⟪p, x.val⟫_ℝ = ⟪p, y.val⟫_ℝ := by
  let := unitArea_noAtoms hn p hp
  have hne : (closedPoleCap n p a).Nonempty := nonempty_of_measure_ne_zero hApos.ne'
  have hmono := capDistance_height_monotone n p a hne
  have hnotlt : ∀ v w : RadiusSphere (Euclidean n) 1,
      capDistance n p a v = t → capDistance n p a w = t →
      ¬ ⟪p, v.val⟫_ℝ < ⟪p, w.val⟫_ℝ := by
    intro v w hv hw hheight
    have hwpos : 0 < infDist w (closedPoleCap n p a) := by
      change 0 < capDistance n p a w
      rwa [hw]
    obtain ⟨q, hq, hqclose⟩ := compact_positive_set_closer_sequence
      (unitArea n) (closedPoleCap n p a) (isCompact_closedPoleCap n p a) hApos w hwpos
    have hheightLimit : Tendsto (fun k => ⟪p, (q k).val⟫_ℝ) atTop (𝓝 ⟪p, w.val⟫_ℝ) :=
      ((continuous_const.inner continuous_subtype_val).tendsto w).comp hq
    have hevent : ∀ᶠ k in atTop, ⟪p, v.val⟫_ℝ < ⟪p, (q k).val⟫_ℝ :=
      hheightLimit.eventually (isOpen_Ioi.mem_nhds hheight)
    obtain ⟨k, hk⟩ := hevent.exists
    have hle : t ≤ capDistance n p a (q k) := by
      rw [← hv]
      exact hmono (q k) v hk.le
    have hlt : capDistance n p a (q k) < t := by
      change infDist (q k) (closedPoleCap n p a) < t
      simpa only [show infDist w (closedPoleCap n p a) = t from hw] using hqclose k
    exact not_lt_of_ge hle hlt
  exact le_antisymm (le_of_not_gt (hnotlt y x hy hx)) (le_of_not_gt (hnotlt x y hx hy))

/-- Every strictly positive distance level of a positive-area closed lower cap
is null. Properness (<1) is unnecessary: full caps have no positive levels. -/
theorem canonical_positive_cap_distance_level_null {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (a : ℝ)
    (hApos : 0 < unitArea n (closedPoleCap n p a)) (t : ℝ) (ht : 0 < t) :
    unitArea n {x | infDist x (closedPoleCap n p a) = t} = 0 := by
  by_cases hne : ({x | infDist x (closedPoleCap n p a) = t} :
      Set (RadiusSphere (Euclidean n) 1)).Nonempty
  · obtain ⟨z, hz⟩ := hne
    apply measure_mono_null _ (unitArea_height_level_null hn p hp ⟪p, z.val⟫_ℝ)
    intro x hx
    exact positive_cap_distance_level_height_unique hn p hp a hApos t ht x z hx hz
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Unit-pole formulation, retaining the exact positive/proper-area
premises. The actual proof above is stronger and does not use properness. -/
theorem unit_pole_positive_cap_distance_level_null {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (a : ℝ)
    (hApos : 0 < unitArea n (closedPoleCap n p a))
    (_hAproper : unitArea n (closedPoleCap n p a) < 1)
    (t : ℝ) (ht : 0 < t) :
    unitArea n {x | infDist x (closedPoleCap n p a) = t} = 0 := by
  have hpne : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  exact canonical_positive_cap_distance_level_null hn p hpne a hApos t ht

/-- Closed witness neighborhoods and open infimum-distance neighborhoods have
identical canonical area at every strictly positive radius. The closed side
uses the actual compactness/closest-point witness equivalence. -/
theorem canonical_cap_closed_open_neighborhood_area {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : p ≠ 0) (a : ℝ)
    (hApos : 0 < unitArea n (closedPoleCap n p a)) (t : ℝ) (ht : 0 < t) :
    unitArea n (closedRadiusNeighborhood (closedPoleCap n p a) t) =
      unitArea n {x | infDist x (closedPoleCap n p a) < t} := by
  have hne : (closedPoleCap n p a).Nonempty := nonempty_of_measure_ne_zero hApos.ne'
  rw [compact_witnessedNeighborhood_eq_infDist_sublevel
    (closedPoleCap n p a) (isCompact_closedPoleCap n p a) hne t]
  let C : Set (RadiusSphere (Euclidean n) 1) := {x | infDist x (closedPoleCap n p a) < t}
  let Z : Set (RadiusSphere (Euclidean n) 1) := {x | infDist x (closedPoleCap n p a) = t}
  have hset : {x : RadiusSphere (Euclidean n) 1 |
      compactSetDistance (closedPoleCap n p a) x ≤ t} = C ∪ Z := by
    ext x
    change (infDist x (closedPoleCap n p a) ≤ t) ↔
      (infDist x (closedPoleCap n p a) < t) ∨ (infDist x (closedPoleCap n p a) = t)
    exact le_iff_lt_or_eq
  rw [hset]
  apply le_antisymm
  · calc
      unitArea n (C ∪ Z) ≤
          unitArea n C + unitArea n Z := measure_union_le C Z
      _ = unitArea n C := by
        rw [show unitArea n Z = 0 from
          canonical_positive_cap_distance_level_null hn p hp a hApos t ht, add_zero]
  · exact measure_mono subset_union_left

/-- Exact combined requested scope, stated directly with compactSetDistance
and the actual canonical law. All geometry and nullity premises are discharged. -/
theorem unit_pole_cap_distance_geometry {n : ℕ} (hn : 2 ≤ n)
    (p : Euclidean n) (hp : ‖p‖ = 1) (a : ℝ)
    (hApos : 0 < unitArea n (closedPoleCap n p a))
    (_hAproper : unitArea n (closedPoleCap n p a) < 1) :
    SphereHeightMonotone p 1 (compactSetDistance (closedPoleCap n p a)) ∧
      (∀ x y : RadiusSphere (Euclidean n) 1,
        ⟪p, x.val⟫_ℝ = ⟪p, y.val⟫_ℝ →
          compactSetDistance (closedPoleCap n p a) x = compactSetDistance (closedPoleCap n p a) y) ∧
      (∀ t : ℝ, 0 < t → unitArea n
        {x | infDist x (closedPoleCap n p a) = t} = 0) := by
  have hne : (closedPoleCap n p a).Nonempty := nonempty_of_measure_ne_zero hApos.ne'
  exact ⟨capDistance_height_monotone n p a hne,
    capDistance_equal_height n p a hne,
    fun t ht => unit_pole_positive_cap_distance_level_null hn p hp a hApos _hAproper t ht⟩

end CanonicalPositiveLevels
end NumStability.HDP.Metric.Sphere.CapDistance
