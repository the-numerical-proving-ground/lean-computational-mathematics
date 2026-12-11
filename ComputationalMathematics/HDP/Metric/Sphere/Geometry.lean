import ComputationalMathematics.HDP.Metric.Sphere.Defs
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Spherical reflections and polarization geometry

Set polarization, reflected-distance comparisons, hemisphere witnesses and
normalized tangent perturbations on actual norm-level sphere carriers.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.Polarization

/-- Closed preferred half: union on H, intersection on its complement. -/
def polarization {X : Type*} (σ : X → X) (H A : Set X) : Set X := by
  classical
  exact {x | if x ∈ H then x ∈ A ∨ σ x ∈ A else x ∈ A ∧ σ x ∈ A}

theorem mem_polarization_pos {X : Type*} (σ : X → X) (H A : Set X)
    {x : X} (hx : x ∈ H) :
    x ∈ polarization σ H A ↔ x ∈ A ∨ σ x ∈ A := by
  classical
  simp only [polarization, mem_ofPred_eq, ite_eq_left hx]

theorem mem_polarization_neg {X : Type*} (σ : X → X) (H A : Set X)
    {x : X} (hx : x ∉ H) :
    x ∈ polarization σ H A ↔ x ∈ A ∧ σ x ∈ A := by
  classical
  simp only [polarization, mem_ofPred_eq, ite_eq_right hx]

/-- Generic one-step pointwise inclusion. No sign restriction on t, no measurability,
closedness, compactness or attainment premise on A, and no global enlargement premise. -/
theorem neighborhood_polarization_subset {X : Type*} [PseudoMetricSpace X]
    (σ : X → X) (hσ : Function.Involutive σ) (hi : Isometry σ)
    (H : Set X) (hcover : ∀ x, x ∈ H ∨ σ x ∈ H)
    (hcompare : ∀ x y, x ∈ H → y ∈ H → dist x y ≤ dist x (σ y))
    (A : Set X) (t : ℝ) :
    closedRadiusNeighborhood (polarization σ H A) t ⊆
      polarization σ H (closedRadiusNeighborhood A t) := by
  classical
  rintro x ⟨y, hy, hxy⟩
  have hss : dist (σ x) (σ y) = dist x y := hi.dist_eq x y
  have hcross : dist (σ x) y = dist x (σ y) := by
    simpa only [hσ y] using hi.dist_eq x (σ y)
  by_cases hxH : x ∈ H
  · apply (mem_polarization_pos σ H (closedRadiusNeighborhood A t) hxH).2
    by_cases hyH : y ∈ H
    · rcases (mem_polarization_pos σ H A hyH).1 hy with hyA | hσyA
      · exact Or.inl ⟨y, hyA, hxy⟩
      · exact Or.inr ⟨σ y, hσyA, by rw [hss]; exact hxy⟩
    · have hyA := ((mem_polarization_neg σ H A hyH).1 hy).1
      exact Or.inl ⟨y, hyA, hxy⟩
  · apply (mem_polarization_neg σ H (closedRadiusNeighborhood A t) hxH).2
    have hσxH : σ x ∈ H := (hcover x).resolve_left hxH
    by_cases hyH : y ∈ H
    · have hnear : dist (σ x) y ≤ dist x y := by
        calc
          dist (σ x) y ≤ dist (σ x) (σ y) := hcompare (σ x) y hσxH hyH
          _ = dist x y := hss
      have hnear' : dist x (σ y) ≤ dist x y := by
        rw [← hcross]
        exact hnear
      rcases (mem_polarization_pos σ H A hyH).1 hy with hyA | hσyA
      · exact ⟨⟨y, hyA, hxy⟩, ⟨y, hyA, hnear.trans hxy⟩⟩
      · exact ⟨⟨σ y, hσyA, hnear'.trans hxy⟩,
          ⟨σ y, hσyA, by rw [hss]; exact hxy⟩⟩
    · rcases (mem_polarization_neg σ H A hyH).1 hy with ⟨hyA, hσyA⟩
      exact ⟨⟨y, hyA, hxy⟩, ⟨σ y, hσyA, by rw [hss]; exact hxy⟩⟩

section ActualReflection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Literal hyperplane reflection with normal e. -/
def reflection (e x : E) : E := x - (2 * ⟪x, e⟫_ℝ) • e

/-- The closed half-space `{x | 0 ≤ ⟪x, e⟫}` on the side of `e`. -/
def preferredHalf (e : E) : Set E := {x | 0 ≤ ⟪x, e⟫_ℝ}

theorem reflection_inner (e : E) (he : ‖e‖ = 1) (x : E) :
    ⟪reflection e x, e⟫_ℝ = -⟪x, e⟫_ℝ := by
  rw [reflection, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he]
  ring

theorem reflection_norm (e : E) (he : ‖e‖ = 1) (x : E) :
    ‖reflection e x‖ = ‖x‖ := by
  have hs : ‖reflection e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [reflection, norm_sub_sq_real, real_inner_smul_right, norm_smul, he,
      Real.norm_eq_abs]
    simp only [mul_one, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hs

theorem reflection_involutive (e : E) (he : ‖e‖ = 1) :
    Function.Involutive (reflection e) := by
  intro x
  change (x - (2 * ⟪x, e⟫_ℝ) • e) -
    (2 * ⟪reflection e x, e⟫_ℝ) • e = x
  rw [reflection_inner e he x, mul_neg, neg_smul]
  abel

theorem reflection_sub (e x y : E) :
    reflection e (x - y) = reflection e x - reflection e y := by
  simp only [reflection, inner_sub_left, mul_sub, sub_smul]
  abel

theorem reflection_isometry (e : E) (he : ‖e‖ = 1) : Isometry (reflection e) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, ← reflection_sub, reflection_norm e he, dist_eq_norm]

/-- Exact four-point squared-distance identity; no side assumptions needed. -/
theorem reflection_four_point_sq (e : E) (he : ‖e‖ = 1) (x y : E) :
    dist x (reflection e y) ^ 2 =
      dist x y ^ 2 + 4 * ⟪x, e⟫_ℝ * ⟪y, e⟫_ℝ := by
  calc
    dist x (reflection e y) ^ 2 =
        ‖x‖ ^ 2 - 2 * ⟪x, reflection e y⟫_ℝ + ‖y‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, reflection_norm e he]
    _ = dist x y ^ 2 + 4 * ⟪x, e⟫_ℝ * ⟪y, e⟫_ℝ := by
      rw [dist_eq_norm, norm_sub_sq_real]
      simp only [reflection, inner_sub_right, real_inner_smul_right]
      ring

/-- Same-half comparison includes the equator, zero points and every ambient dimension. -/
theorem reflection_same_half_dist_le (e : E) (he : ‖e‖ = 1) (x y : E)
    (hx : x ∈ preferredHalf e) (hy : y ∈ preferredHalf e) :
    dist x y ≤ dist x (reflection e y) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).1
  have hprod : 0 ≤ ⟪x, e⟫_ℝ * ⟪y, e⟫_ℝ := mul_nonneg hx hy
  rw [reflection_four_point_sq e he]
  linarith

theorem reflection_half_cover (e : E) (he : ‖e‖ = 1) (x : E) :
    x ∈ preferredHalf e ∨ reflection e x ∈ preferredHalf e := by
  by_cases hx : 0 ≤ ⟪x, e⟫_ℝ
  · exact Or.inl hx
  · apply Or.inr
    change 0 ≤ ⟪reflection e x, e⟫_ℝ
    rw [reflection_inner e he]
    linarith

/-- The actual geometric instantiation, not a global isoperimetric premise. -/
theorem reflection_neighborhood_polarization_subset (e : E) (he : ‖e‖ = 1)
    (A : Set E) (t : ℝ) :
    closedRadiusNeighborhood (polarization (reflection e) (preferredHalf e) A) t ⊆
      polarization (reflection e) (preferredHalf e) (closedRadiusNeighborhood A t) := by
  exact neighborhood_polarization_subset (reflection e) (reflection_involutive e he)
    (reflection_isometry e he) (preferredHalf e) (reflection_half_cover e he)
    (reflection_same_half_dist_le e he) A t

/-- Shared half-boundary points are fixed, with no measure-zero hypothesis. -/
theorem reflection_both_half_fixed (e : E) (he : ‖e‖ = 1) (x : E)
    (hx : x ∈ preferredHalf e) (hσx : reflection e x ∈ preferredHalf e) :
    reflection e x = x := by
  have hneg : 0 ≤ -⟪x, e⟫_ℝ := by
    change 0 ≤ ⟪reflection e x, e⟫_ℝ at hσx
    rwa [reflection_inner e he] at hσx
  have hzero : ⟪x, e⟫_ℝ = 0 := by
    change 0 ≤ ⟪x, e⟫_ℝ at hx
    linarith
  simp only [reflection, hzero, mul_zero, zero_smul, sub_zero]

end ActualReflection

section FixedRadiusSphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection in the hyperplane with unit normal `e`, restricted to the sphere of radius `R`.
-/
def sphereReflection (e : E) (he : ‖e‖ = 1) (R : ℝ)
    (x : RadiusSphere E R) : RadiusSphere E R :=
  ⟨reflection e x.val, (reflection_norm e he x.val).trans x.property⟩

/-- The closed hemisphere of points `x` of the sphere of radius `R` with `0 ≤ ⟪x, e⟫`. -/
def spherePreferredHalf (e : E) (R : ℝ) : Set (RadiusSphere E R) :=
  {x | 0 ≤ ⟪x.val, e⟫_ℝ}

theorem sphereReflection_involutive (e : E) (he : ‖e‖ = 1) (R : ℝ) :
    Function.Involutive (sphereReflection e he R) := by
  intro x
  apply Subtype.ext
  exact reflection_involutive e he x.val

theorem sphereReflection_isometry (e : E) (he : ‖e‖ = 1) (R : ℝ) :
    Isometry (sphereReflection e he R) := by
  apply Isometry.of_dist_eq
  intro x y
  exact (reflection_isometry e he).dist_eq x.val y.val

/-- Intrinsic sphere domain with its induced chordal metric and actual witnesses. -/
theorem sphere_neighborhood_polarization_subset (e : E) (he : ‖e‖ = 1)
    (R : ℝ) (A : Set (RadiusSphere E R)) (t : ℝ) :
    closedRadiusNeighborhood (polarization (sphereReflection e he R)
      (spherePreferredHalf e R) A) t ⊆
    polarization (sphereReflection e he R) (spherePreferredHalf e R)
      (closedRadiusNeighborhood A t) := by
  apply neighborhood_polarization_subset (sphereReflection e he R)
    (sphereReflection_involutive e he R) (sphereReflection_isometry e he R)
    (spherePreferredHalf e R)
  · intro x
    exact reflection_half_cover e he x.val
  · intro x y hx hy
    exact reflection_same_half_dist_le e he x.val y.val hx hy

end FixedRadiusSphere

section MeasurablePolarization
variable {X : Type*} [MeasurableSpace X]

/-- Measurable input polarization uses only finite Boolean operations and a preimage.
This does not assert measurability of the witnessed neighborhood for arbitrary A. -/
theorem measurableSet_polarization (σ : X → X) (hσm : Measurable σ)
    (H A : Set X) (hH : MeasurableSet H) (hA : MeasurableSet A) :
    MeasurableSet (polarization σ H A) := by
  classical
  have heq : polarization σ H A =
      (H ∩ (A ∪ σ ⁻¹' A)) ∪ (Hᶜ ∩ (A ∩ σ ⁻¹' A)) := by
    ext x
    by_cases hx : x ∈ H <;> simp [polarization, hx]
  rw [heq]
  exact (hH.inter (hA.union (hA.preimage hσm))).union
    (hH.compl.inter (hA.inter (hA.preimage hσm)))

omit [MeasurableSpace X] in
/-- Added points are precisely reflections of removed points. Shared-half points
must be fixed; they require no null-set convention and are never moved. -/
theorem polarization_added_eq_preimage_removed (σ : X → X)
    (hσ : Function.Involutive σ) (H : Set X)
    (hcover : ∀ x, x ∈ H ∨ σ x ∈ H)
    (hfixed : ∀ x, x ∈ H → σ x ∈ H → σ x = x) (A : Set X) :
    polarization σ H A \ A = σ ⁻¹' (A \ polarization σ H A) := by
  classical
  ext x
  change (x ∈ polarization σ H A ∧ x ∉ A) ↔
    (σ x ∈ A ∧ σ x ∉ polarization σ H A)
  constructor
  · rintro ⟨hxP, hxA⟩
    have hxH : x ∈ H := by
      by_contra hxH
      exact hxA ((mem_polarization_neg σ H A hxH).1 hxP).1
    have hσxA : σ x ∈ A :=
      ((mem_polarization_pos σ H A hxH).1 hxP).resolve_left hxA
    refine ⟨hσxA, ?_⟩
    intro hσxP
    by_cases hσxH : σ x ∈ H
    · exact hxA (by simpa only [hfixed x hxH hσxH] using hσxA)
    · have h := ((mem_polarization_neg σ H A hσxH).1 hσxP).2
      exact hxA (by simpa only [hσ x] using h)
  · rintro ⟨hσxA, hσxP⟩
    have hσxH : σ x ∉ H := by
      intro h
      exact hσxP ((mem_polarization_pos σ H A h).2 (Or.inl hσxA))
    have hxH : x ∈ H := (hcover x).resolve_right hσxH
    have hxA : x ∉ A := by
      intro h
      apply hσxP
      apply (mem_polarization_neg σ H A hσxH).2
      exact ⟨hσxA, by simpa only [hσ x] using h⟩
    exact ⟨(mem_polarization_pos σ H A hxH).2 (Or.inr hσxA), hxA⟩

/-- Exact preservation for an actual reflection-invariant measure, without finite
measure, an equator-null premise, subtraction of infinite measures, or an iso bound. -/
theorem measure_polarization (σ : X → X) (hσ : Function.Involutive σ)
    (hσm : Measurable σ) (H : Set X) (hH : MeasurableSet H)
    (hcover : ∀ x, x ∈ H ∨ σ x ∈ H)
    (hfixed : ∀ x, x ∈ H → σ x ∈ H → σ x = x)
    (μ : Measure X) (hμ : Measure.map σ μ = μ)
    (A : Set X) (hA : MeasurableSet A) : μ (polarization σ H A) = μ A := by
  have hP : MeasurableSet (polarization σ H A) :=
    measurableSet_polarization σ hσm H A hH hA
  have hadd : μ (polarization σ H A \ A) = μ (A \ polarization σ H A) := by
    rw [polarization_added_eq_preimage_removed σ hσ H hcover hfixed A]
    exact Measure.measure_preimage_of_map_eq_self hμ hσm.aemeasurable (hA.diff hP).nullMeasurableSet
  calc
    μ (polarization σ H A) =
        μ (polarization σ H A ∩ A) + μ (polarization σ H A \ A) :=
      (measure_inter_add_sdiff (polarization σ H A) hA).symm
    _ = μ (A ∩ polarization σ H A) + μ (A \ polarization σ H A) := by
      rw [Set.inter_comm (polarization σ H A) A, hadd]
    _ = μ A := measure_inter_add_sdiff A hP

end MeasurablePolarization

section ActualReflectionMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_preferredHalf (e : E) : MeasurableSet (preferredHalf e) := by
  have hinner : Continuous (fun x : E => ⟪x, e⟫_ℝ) :=
    continuous_id.inner continuous_const
  exact (isClosed_le continuous_const hinner).measurableSet

theorem measurable_reflection (e : E) (he : ‖e‖ = 1) : Measurable (reflection e) :=
  (reflection_isometry e he).continuous.measurable

/-- The measure is an explicit genuine measure, with its actual reflection-map
invariance as input. No equator-null assumption is needed, even for atomic measures. -/
theorem reflection_measure_polarization (e : E) (he : ‖e‖ = 1)
    (μ : Measure E) (hμ : Measure.map (reflection e) μ = μ)
    (A : Set E) (hA : MeasurableSet A) :
    μ (polarization (reflection e) (preferredHalf e) A) = μ A := by
  exact measure_polarization (reflection e) (reflection_involutive e he)
    (measurable_reflection e he) (preferredHalf e) (measurableSet_preferredHalf e)
    (reflection_half_cover e he) (reflection_both_half_fixed e he) μ hμ A hA

end ActualReflectionMeasure
end NumStability.HDP.Metric.Sphere.Polarization


namespace NumStability.HDP.Metric.Sphere.Geometry
open NumStability.HDP.Metric.Sphere.Polarization

section Reflection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The reflection in the hyperplane with unit normal `u`, as a linear isometric equivalence. -/
def reflectionLinearIsometry (u : E) (hu : ‖u‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toFun := reflection u
  invFun := reflection u
  left_inv := reflection_involutive u hu
  right_inv := reflection_involutive u hu
  map_add' := by
    intro x y
    simp only [reflection,inner_add_left,mul_add,add_smul]
    abel
  map_smul' := by
    intro a x
    simp only [reflection,real_inner_smul_left,smul_sub,smul_smul,RingHom.id_apply]
    congr 1
    ring_nf
  norm_map' := reflection_norm u hu
end Reflection

end NumStability.HDP.Metric.Sphere.Geometry


namespace NumStability.HDP.Metric.Sphere.Geometry
open scoped InnerProductSpace
section InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A literal reflected point: no concentration or hemisphere bound is assumed. -/
theorem reflection_data (x e : E) (he : ‖e‖ = 1)
    (ha : 0 ≤ ⟪x, e⟫_ℝ) :
    ∃ y : E, ‖y‖ = ‖x‖ ∧
      ⟪y, e⟫_ℝ = -⟪x, e⟫_ℝ ∧
      dist x y = 2 * ⟪x, e⟫_ℝ := by
  let a : ℝ := ⟪x, e⟫_ℝ
  let y : E := x - (2 * a) • e
  have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    dsimp [y]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he,
      Real.norm_eq_abs]
    simp only [mul_one, sq_abs]
    dsimp [a]
    ring
  have hy_norm : ‖y‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).1 hy_sq
  have hy_inner : ⟪y, e⟫_ℝ = -a := by
    dsimp [y]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    dsimp [a]
    ring
  have hsub : x - y = (2 * a) • e := by
    dsimp [y]
    abel
  have hd : dist x y = 2 * a := by
    rw [dist_eq_norm, hsub, norm_smul, he, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (mul_nonneg (by norm_num) ha)]
  exact ⟨y, hy_norm, hy_inner, hd⟩

/-- Factor 2 is valid in every real inner product space with a unit normal. -/
theorem hemisphere_factor_two (x e : E) (he : ‖e‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (hcoord : ⟪x, e⟫_ℝ ≤ t / 2) :
    ∃ y : E, ‖y‖ = ‖x‖ ∧ ⟪y, e⟫_ℝ ≤ 0 ∧ dist x y ≤ t := by
  by_cases hnonpos : ⟪x, e⟫_ℝ ≤ 0
  · exact ⟨x, rfl, hnonpos, by simpa using ht⟩
  · have hnonneg : 0 ≤ ⟪x, e⟫_ℝ := le_of_lt (lt_of_not_ge hnonpos)
    rcases reflection_data x e he hnonneg with ⟨y, hy_norm, hy_inner, hd⟩
    refine ⟨y, hy_norm, ?_, ?_⟩
    · rw [hy_inner]
      linarith
    · rw [hd]
      linarith


end InnerProductGeometry
end NumStability.HDP.Metric.Sphere.Geometry


namespace NumStability.HDP.Metric.Sphere.Geometry
open NumStability.HDP.Metric.Sphere.Polarization

section UnitTangentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_dist_sq (x y : RadiusSphere E 1) :
    dist x y ^ 2 = 2 - 2 * ⟪x.val, y.val⟫_ℝ := by
  change dist x.val y.val ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, x.property, y.property]
  ring

/-- The component `y - ⟪x, y⟫ • x` of `y` orthogonal to `x`, a tangent vector to the unit sphere at
`x`. -/
def sphereTangent (x y : RadiusSphere E 1) : E :=
  y.val - ⟪x.val, y.val⟫_ℝ • x.val

theorem sphereTangent_orthogonal (x y : RadiusSphere E 1) :
    ⟪x.val, sphereTangent x y⟫_ℝ = 0 := by
  simp only [sphereTangent, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, x.property, one_pow, mul_one, sub_self]

theorem sphereTangent_norm_sq (x y : RadiusSphere E 1) :
    ‖sphereTangent x y‖ ^ 2 = 1 - ⟪x.val, y.val⟫_ℝ ^ 2 := by
  simp only [sphereTangent, norm_sub_sq_real, y.property, x.property, norm_smul,
    Real.norm_eq_abs, mul_one, real_inner_smul_right, real_inner_comm y.val x.val,
    one_pow, sq_abs]
  ring

theorem tangentPerturb_ne_zero (x y : RadiusSphere E 1) (s : ℝ) :
    x.val + s • sphereTangent x y ≠ 0 := by
  have h : ⟪x.val, x.val + s • sphereTangent x y⟫_ℝ = 1 := by
    rw [inner_add_right, real_inner_smul_right, sphereTangent_orthogonal,
      mul_zero, add_zero, real_inner_self_eq_norm_sq, x.property]
    norm_num
  intro hz
  rw [hz, inner_zero_right] at h
  norm_num at h

/-- The unit-sphere point obtained by normalizing `x + s • sphereTangent x y`. -/
def tangentPush (x y : RadiusSphere E 1) (s : ℝ) : RadiusSphere E 1 :=
  ⟨‖x.val + s • sphereTangent x y‖⁻¹ • (x.val + s • sphereTangent x y),
    norm_smul_inv_norm (𝕜 := ℝ) (tangentPerturb_ne_zero x y s)⟩

theorem tangentPerturb_norm_sq (x y : RadiusSphere E 1) (s : ℝ) :
    ‖x.val + s • sphereTangent x y‖ ^ 2 =
      1 + s ^ 2 * (1 - ⟪x.val, y.val⟫_ℝ ^ 2) := by
  simp only [norm_add_sq_real, x.property, one_pow, real_inner_smul_right,
    sphereTangent_orthogonal, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, sphereTangent_norm_sq]

/-- Moving a positive amount less than one along the actual tangent toward y
strictly increases its inner product with y whenever x and y are not collinear. -/
theorem tangentPush_inner_gt (x y : RadiusSphere E 1)
    (hlo : -1 < ⟪x.val, y.val⟫_ℝ) (hhi : ⟪x.val, y.val⟫_ℝ < 1)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ⟪x.val, y.val⟫_ℝ < ⟪(tangentPush x y s).val, y.val⟫_ℝ := by
  let b : ℝ := ⟪x.val, y.val⟫_ℝ
  let c : ℝ := 1 - b ^ 2
  let N : ℝ := ‖x.val + s • sphereTangent x y‖
  have hc : 0 < c := by
    dsimp [c, b]
    nlinarith [mul_pos (by linarith : 0 < 1 + ⟪x.val, y.val⟫_ℝ)
      (by linarith : 0 < 1 - ⟪x.val, y.val⟫_ℝ)]
  have hN : N ^ 2 = 1 + s ^ 2 * c := tangentPerturb_norm_sq x y s
  have hNnonneg : 0 ≤ N := norm_nonneg _
  have hNge : 1 ≤ N := (one_le_sq_iff₀ hNnonneg).1 (by
    nlinarith [mul_nonneg (sq_nonneg s) hc.le])
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hNge
  have hNupper : N ≤ 1 + s ^ 2 * c := by
    nlinarith [sq_nonneg (N - 1), mul_nonneg (sq_nonneg s) hc.le]
  have hb : b ≤ 1 := hhi.le
  have hbound : b * N ≤ b + s ^ 2 * c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hNge)]
  have hstep : s ^ 2 * c < s * c :=
    mul_lt_mul_of_pos_right (by nlinarith [mul_pos hs (sub_pos.mpr hs1)] : s ^ 2 < s) hc
  have hstrict : b * N < b + s * c := lt_of_le_of_lt hbound (by linarith)
  have hnum : ⟪x.val + s • sphereTangent x y, y.val⟫_ℝ = b + s * c := by
    simp only [inner_add_left, real_inner_smul_left, sphereTangent, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, y.property, one_pow]
    dsimp [b, c]
    ring
  change b < ⟪N⁻¹ • (x.val + s • sphereTangent x y), y.val⟫_ℝ
  rw [real_inner_smul_left, hnum, ← div_eq_inv_mul]
  exact (lt_div_iff₀ hNpos).2 hstrict

theorem tangentPush_dist_lt (x y : RadiusSphere E 1)
    (hlo : -1 < ⟪x.val, y.val⟫_ℝ) (hhi : ⟪x.val, y.val⟫_ℝ < 1)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : dist (tangentPush x y s) y < dist x y := by
  have h := tangentPush_inner_gt x y hlo hhi s hs hs1
  have hsq₁ := unit_dist_sq (tangentPush x y s) y
  have hsq₂ := unit_dist_sq x y
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).1 (by linarith)

/-- Normalization is genuinely continuous at s=0 because the actual perturbation
has norm tending to one. This proves convergence on the actual sphere subtype. -/
theorem tangentPush_tendsto (x y : RadiusSphere E 1) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k => tangentPush x y (s k)) atTop (𝓝 x) := by
  have hw : Tendsto (fun k => x.val + s k • sphereTangent x y) atTop (𝓝 x.val) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := x.val)).add (hs.smul (tendsto_const_nhds (x := sphereTangent x y)))
  have hnorm : Tendsto (fun k => ‖x.val + s k • sphereTangent x y‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [x.property] using hw.norm
  have hinv : Tendsto (fun k => ‖x.val + s k • sphereTangent x y‖⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa only [inv_one] using hnorm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  apply tendsto_subtype_rng.mpr
  simpa only [one_smul] using! hinv.smul hw

end UnitTangentGeometry

end NumStability.HDP.Metric.Sphere.Geometry
