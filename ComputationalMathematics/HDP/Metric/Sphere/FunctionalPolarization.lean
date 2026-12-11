import ComputationalMathematics.HDP.Metric.Sphere.Geometry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Connected

/-!
# Functional polarization and varying spherical normals

Max/min polarization preserves continuity and Lipschitz bounds. Exact dependence
on the reflecting normal handles equators and the degenerate zero-pole case.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology BigOperators
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
set_option backward.isDefEq.respectTransparency false

namespace NumStability.HDP.Metric.Sphere.FunctionalPolarization
open NumStability.HDP.Metric.Sphere.Polarization
open scoped InnerProductSpace
open Set

/-- Sort the two reflected values toward the closed preferred half. -/
def functionalPolarization {X : Type*} (σ : X → X) (H : Set X)
    (f : X → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ H then max (f x) (f (σ x)) else min (f x) (f (σ x))

theorem functionalPolarization_pos {X : Type*} (σ : X → X) (H : Set X)
    (f : X → ℝ) {x : X} (hx : x ∈ H) :
    functionalPolarization σ H f x = max (f x) (f (σ x)) := by
  classical
  simp only [functionalPolarization, ite_eq_left hx]

theorem functionalPolarization_neg {X : Type*} (σ : X → X) (H : Set X)
    (f : X → ℝ) {x : X} (hx : x ∉ H) :
    functionalPolarization σ H f x = min (f x) (f (σ x)) := by
  classical
  simp only [functionalPolarization, ite_eq_right hx]

/-- Pure scalar bound used only in the cross-half Lipschitz case. -/
theorem max_le_min_add_of_four_bounds {a b c d D : ℝ}
    (hac : a ≤ c + D) (had : a ≤ d + D)
    (hbc : b ≤ c + D) (hbd : b ≤ d + D) :
    max a b ≤ min c d + D := by
  rcases le_total c d with hcd | hdc
  · rw [min_eq_left hcd]
    exact max_le hac hbc
  · rw [min_eq_right hdc]
    exact max_le had hbd

/-- Generic preservation with the same NNReal constant, including L=0.
The same-half comparison is supplied as actual geometry, not as an iso bound. -/
theorem functionalPolarization_lipschitz {X : Type*} [PseudoMetricSpace X]
    (σ : X → X) (hσ : Function.Involutive σ) (hi : Isometry σ)
    (H : Set X) (hcover : ∀ x, x ∈ H ∨ σ x ∈ H)
    (hcompare : ∀ x y, x ∈ H → y ∈ H → dist x y ≤ dist x (σ y))
    {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith L (functionalPolarization σ H f) := by
  classical
  have hfs : LipschitzWith L (fun x => f (σ x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (f (σ x)) (f (σ y)) ≤ (L : ℝ) * dist (σ x) (σ y) :=
        hf.dist_le_mul (σ x) (σ y)
      _ = (L : ℝ) * dist x y := by rw [hi.dist_eq x y]
  have hmax : LipschitzWith L (fun x => max (f x) (f (σ x))) := by
    simpa only [max_self] using hf.max hfs
  have hmin : LipschitzWith L (fun x => min (f x) (f (σ x))) := by
    simpa only [max_self] using hf.min hfs
  apply LipschitzWith.of_le_add_mul L
  intro x y
  by_cases hx : x ∈ H
  · rw [functionalPolarization_pos σ H f hx]
    by_cases hy : y ∈ H
    · rw [functionalPolarization_pos σ H f hy]
      exact hmax.le_add_mul x y
    · rw [functionalPolarization_neg σ H f hy]
      have hσy : σ y ∈ H := (hcover y).resolve_left hy
      have hd : dist x (σ y) ≤ dist x y := by
        calc
          dist x (σ y) ≤ dist x (σ (σ y)) := hcompare x (σ y) hx hσy
          _ = dist x y := by rw [hσ y]
      have hd' : dist (σ x) y ≤ dist x y := by
        have heq : dist (σ x) y = dist x (σ y) := by
          simpa only [hσ y] using hi.dist_eq x (σ y)
        exact heq.le.trans hd
      apply max_le_min_add_of_four_bounds
      · exact hf.le_add_mul x y
      · exact (hf.le_add_mul x (σ y)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd L.coe_nonneg))
      · exact (hf.le_add_mul (σ x) y).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' L.coe_nonneg))
      · simpa only [hi.dist_eq x y] using hf.le_add_mul (σ x) (σ y)
  · rw [functionalPolarization_neg σ H f hx]
    by_cases hy : y ∈ H
    · rw [functionalPolarization_pos σ H f hy]
      calc
        min (f x) (f (σ x)) ≤ f x := min_le_left _ _
        _ ≤ f y + (L : ℝ) * dist x y := hf.le_add_mul x y
        _ ≤ max (f y) (f (σ y)) + (L : ℝ) * dist x y :=
          add_le_add (le_max_left _ _) le_rfl
    · rw [functionalPolarization_neg σ H f hy]
      exact hmin.le_add_mul x y

/-- Literal strict-superlevel identity; no topology or measurability is assumed. -/
theorem functionalPolarization_superlevel {X : Type*} (σ : X → X)
    (H : Set X) (f : X → ℝ) (a : ℝ) :
    {x | a < functionalPolarization σ H f x} =
      polarization σ H {x | a < f x} := by
  classical
  ext x
  by_cases hx : x ∈ H <;>
    simp [functionalPolarization, polarization, hx]

/-- Continuity by the closed-half gluing theorem. No Lipschitz hypothesis is used.
The boundary values agree because actual reflection fixes the zero level. -/
theorem continuous_functionalPolarization {X : Type*} [TopologicalSpace X]
    (σ : X → X) (hσc : Continuous σ) (a : X → ℝ) (ha : Continuous a)
    (hboundary : ∀ x, a x = 0 → σ x = x)
    {f : X → ℝ} (hf : Continuous f) :
    Continuous (functionalPolarization σ {x | 0 ≤ a x} f) := by
  classical
  have hfg : ∀ x, (0 : ℝ) = a x → max (f x) (f (σ x)) = min (f x) (f (σ x)) := by
    intro x hx
    rw [hboundary x hx.symm]
    simp only [max_self, min_self]
  simpa only [functionalPolarization, Set.mem_ofPred_eq] using!
    (hf.max (hf.comp hσc)).if_le (hf.min (hf.comp hσc)) continuous_const ha hfg

section ActualReflection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The functional polarization of `f` with respect to `reflection u` and the closed half-space
where `0 ≤ ⟪x, u⟫_ℝ`. -/
def reflectionFunctionalPolarization (u : E) (f : E → ℝ) : E → ℝ :=
  functionalPolarization (reflection u) (preferredHalf u) f

theorem reflection_eq_self_of_inner_zero (u x : E) (hx : ⟪x, u⟫_ℝ = 0) :
    reflection u x = x := by
  simp only [reflection, hx, mul_zero, zero_smul, sub_zero]

theorem continuous_reflectionFunctionalPolarization (u : E) (hu : ‖u‖ = 1)
    {f : E → ℝ} (hf : Continuous f) :
    Continuous (reflectionFunctionalPolarization u f) := by
  exact continuous_functionalPolarization (reflection u) (reflection_isometry u hu).continuous
    (fun x => ⟪x, u⟫_ℝ) (continuous_id.inner continuous_const)
    (reflection_eq_self_of_inner_zero u) hf

theorem lipschitz_reflectionFunctionalPolarization (u : E) (hu : ‖u‖ = 1)
    {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith L (reflectionFunctionalPolarization u f) := by
  exact functionalPolarization_lipschitz (reflection u) (reflection_involutive u hu)
    (reflection_isometry u hu) (preferredHalf u) (reflection_half_cover u hu)
    (reflection_same_half_dist_le u hu) hf

/-- The pole height of an actual reflected point. -/
theorem reflection_pole_height (p u x : E) :
    ⟪p, reflection u x⟫_ℝ = ⟪p, x⟫_ℝ - 2 * ⟪x, u⟫_ℝ * ⟪p, u⟫_ℝ := by
  rw [reflection, inner_sub_right, real_inner_smul_right]

/-- A genuine normalized normal exchanging any two distinct equal-radius points.
No ambient dimension or positive radius premise; p need not even be unit. -/
theorem exists_pole_favoring_reflection (p x y : E) (hne : x ≠ y)
    (hr : ‖x‖ = ‖y‖) (hh : ⟪p, y⟫_ℝ ≤ ⟪p, x⟫_ℝ) :
    ∃ u : E, ‖u‖ = 1 ∧ 0 ≤ ⟪p, u⟫_ℝ ∧
      x ∈ preferredHalf u ∧ reflection u x = y := by
  let v : E := x - y
  let d : ℝ := ‖v‖
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hdpos : 0 < d := norm_pos_iff.mpr hv
  have hdne : d ≠ 0 := ne_of_gt hdpos
  let u : E := d⁻¹ • v
  have hu : ‖u‖ = 1 := by
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have hxx : 2 * ⟪x, v⟫_ℝ = d ^ 2 := by
    have hinner : ⟪x, v⟫_ℝ = ‖x‖ ^ 2 - ⟪x, y⟫_ℝ := by
      dsimp [v]
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hnorm := norm_sub_sq_real x y
    have hrsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) hr
    change 2 * ⟪x, v⟫_ℝ = ‖x - y‖ ^ 2
    nlinarith [hinner]
  have hxu : ⟪x, u⟫_ℝ = d⁻¹ * ⟪x, v⟫_ℝ := by
    dsimp [u]
    rw [real_inner_smul_right]
  have hscale : (2 * ⟪x, u⟫_ℝ) * d⁻¹ = 1 := by
    rw [hxu]
    field_simp [hdne]
    nlinarith [hxx]
  have hpu : 0 ≤ ⟪p, u⟫_ℝ := by
    dsimp [u, v]
    rw [real_inner_smul_right, inner_sub_right]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hdpos)) (sub_nonneg.mpr hh)
  have hxhalf : x ∈ preferredHalf u := by
    change 0 ≤ ⟪x, u⟫_ℝ
    rw [hxu]
    have hvnonneg : 0 ≤ ⟪x, v⟫_ℝ := by nlinarith [sq_nonneg d]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hdpos)) hvnonneg
  have hreflect : reflection u x = y := by
    calc
      reflection u x = x - (2 * ⟪x, u⟫_ℝ) • (d⁻¹ • v) := rfl
      _ = x - v := by rw [smul_smul, hscale, one_smul]
      _ = y := by dsimp [v]; abel
  exact ⟨u, hu, hpu, hxhalf, hreflect⟩

/-- Strictly larger pole height yields a strictly pole-favoring normal.
The non-strict result above is intentionally retained for equal-height pairs. -/
theorem exists_strict_pole_favoring_reflection (p x y : E)
    (hr : ‖x‖ = ‖y‖) (hh : ⟪p, y⟫_ℝ < ⟪p, x⟫_ℝ) :
    ∃ u : E, ‖u‖ = 1 ∧ 0 < ⟪p, u⟫_ℝ ∧
      x ∈ preferredHalf u ∧ reflection u x = y := by
  have hne : x ≠ y := by
    intro h
    subst y
    exact (lt_irrefl _) hh
  rcases exists_pole_favoring_reflection p x y hne hr hh.le with
    ⟨u, hu, hpu, hx, hσ⟩
  have heq := reflection_pole_height p u x
  rw [hσ] at heq
  have hpos : 0 < ⟪p, u⟫_ℝ := by
    by_contra h
    have hz : ⟪p, u⟫_ℝ = 0 := le_antisymm (le_of_not_gt h) hpu
    rw [hz, mul_zero, sub_zero] at heq
    exact hh.ne heq
  exact ⟨u, hu, hpos, hx, hσ⟩

/-- Pointwise invariance under every pole-favoring polarization. -/
def AmbientPoleFixed (p : E) (f : E → ℝ) : Prop :=
  ∀ u : E, ‖u‖ = 1 → 0 ≤ ⟪p, u⟫_ℝ → reflectionFunctionalPolarization u f = f

/-- Invariance gives height monotonicity on each sphere; continuity is unnecessary. -/
theorem ambient_fixed_height_order (p : E) {f : E → ℝ} (hf : AmbientPoleFixed p f)
    (x y : E) (hr : ‖x‖ = ‖y‖) (hh : ⟪p, y⟫_ℝ ≤ ⟪p, x⟫_ℝ) : f y ≤ f x := by
  by_cases hxy : x = y
  · subst y; exact le_rfl
  · rcases exists_pole_favoring_reflection p x y hxy hr hh with
      ⟨u, hu, hpu, hx, hσ⟩
    have h := congrFun (hf u hu hpu) x
    have heq : max (f x) (f y) = f x := by
      simpa only [reflectionFunctionalPolarization,
        functionalPolarization_pos (reflection u) (preferredHalf u) f hx, hσ] using h
    exact (le_max_right (f x) (f y)).trans heq.le

end ActualReflection

section ActualReflectionMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact superlevel equimeasurability for the actual invariant measure.
This does not assert convergence of iterated polarizations. -/
theorem reflectionFunctionalPolarization_measure_superlevel (u : E) (hu : ‖u‖ = 1)
    (μ : MeasureTheory.Measure E) (hμ : MeasureTheory.Measure.map (reflection u) μ = μ)
    (f : E → ℝ) (hf : Measurable f) (a : ℝ) :
    μ {x | a < reflectionFunctionalPolarization u f x} = μ {x | a < f x} := by
  change μ {x | a < functionalPolarization (reflection u) (preferredHalf u) f x} = _
  rw [functionalPolarization_superlevel]
  exact reflection_measure_polarization u hu μ hμ _
    (measurableSet_lt measurable_const hf)

end ActualReflectionMeasure

section Sphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The functional polarization of a function on the sphere of radius `R` with respect to the
reflection determined by the unit vector `u`. -/
def sphereFunctionalPolarization (u : E) (hu : ‖u‖ = 1) (R : ℝ)
    (f : RadiusSphere E R → ℝ) : RadiusSphere E R → ℝ :=
  functionalPolarization (sphereReflection u hu R) (spherePreferredHalf u R) f

theorem sphereReflection_eq_self_of_inner_zero (u : E) (hu : ‖u‖ = 1)
    (R : ℝ) (x : RadiusSphere E R) (hx : ⟪x.val, u⟫_ℝ = 0) :
    sphereReflection u hu R x = x := by
  apply Subtype.ext
  exact reflection_eq_self_of_inner_zero u x.val hx

theorem continuous_sphereFunctionalPolarization (u : E) (hu : ‖u‖ = 1)
    (R : ℝ) {f : RadiusSphere E R → ℝ} (hf : Continuous f) :
    Continuous (sphereFunctionalPolarization u hu R f) := by
  exact continuous_functionalPolarization (sphereReflection u hu R)
    (sphereReflection_isometry u hu R).continuous
    (fun x : RadiusSphere E R => ⟪x.val, u⟫_ℝ)
    (continuous_subtype_val.inner continuous_const)
    (sphereReflection_eq_self_of_inner_zero u hu R) hf

theorem lipschitz_sphereFunctionalPolarization (u : E) (hu : ‖u‖ = 1)
    (R : ℝ) {L : ℝ≥0} {f : RadiusSphere E R → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith L (sphereFunctionalPolarization u hu R f) := by
  apply functionalPolarization_lipschitz (sphereReflection u hu R)
    (sphereReflection_involutive u hu R) (sphereReflection_isometry u hu R)
    (spherePreferredHalf u R)
  · intro x
    exact reflection_half_cover u hu x.val
  · intro x y hx hy
    exact reflection_same_half_dist_le u hu x.val y.val hx hy
  · exact hf

/-- Invariance is stated on the actual radius-R subtype, not on an extension of f. -/
def SpherePoleFixed (p : E) (R : ℝ) (f : RadiusSphere E R → ℝ) : Prop :=
  ∀ (u : E) (hu : ‖u‖ = 1), 0 ≤ ⟪p, u⟫_ℝ → sphereFunctionalPolarization u hu R f = f

/-- The function `f` on the sphere is nondecreasing in the height `⟪p, x⟫_ℝ`. -/
def SphereHeightMonotone (p : E) (R : ℝ) (f : RadiusSphere E R → ℝ) : Prop :=
  ∀ (x y : RadiusSphere E R), ⟪p, y.val⟫_ℝ ≤ ⟪p, x.val⟫_ℝ → f y ≤ f x

/-- Equal pole heights are included, using normals perpendicular to the pole. -/
theorem sphere_fixed_height_order (p : E) (R : ℝ) {f : RadiusSphere E R → ℝ}
    (hf : SpherePoleFixed p R f) : SphereHeightMonotone p R f := by
  intro x y hh
  by_cases hxy : x = y
  · subst y; exact le_rfl
  · have hne : x.val ≠ y.val := by
      intro h
      exact hxy (Subtype.ext h)
    rcases exists_pole_favoring_reflection p x.val y.val hne
      (x.property.trans y.property.symm) hh with ⟨u, hu, hpu, hx, hσ⟩
    have hxH : x ∈ spherePreferredHalf u R := hx
    have hσsphere : sphereReflection u hu R x = y := by
      apply Subtype.ext
      exact hσ
    have h := congrFun (hf u hu hpu) x
    have heq : max (f x) (f y) = f x := by
      simpa only [sphereFunctionalPolarization,
        functionalPolarization_pos (sphereReflection u hu R) (spherePreferredHalf u R) f hxH,
        hσsphere] using h
    exact (le_max_right (f x) (f y)).trans heq.le

theorem sphere_fixed_equal_height (p : E) (R : ℝ) {f : RadiusSphere E R → ℝ}
    (hf : SpherePoleFixed p R f) (x y : RadiusSphere E R)
    (hh : ⟪p, x.val⟫_ℝ = ⟪p, y.val⟫_ℝ) : f x = f y := by
  exact le_antisymm (sphere_fixed_height_order p R hf y x hh.le)
    (sphere_fixed_height_order p R hf x y hh.ge)

/-- Converse: monotone pole-height profiles are fixed by every allowed polarization.
No continuity, cap-minimality or global convergence statement is an assumption. -/
theorem sphere_height_order_fixed (p : E) (R : ℝ) {f : RadiusSphere E R → ℝ}
    (hf : SphereHeightMonotone p R f) : SpherePoleFixed p R f := by
  classical
  intro u hu hpu
  funext x
  have hh : ⟪p, (sphereReflection u hu R x).val⟫_ℝ =
      ⟪p, x.val⟫_ℝ - 2 * ⟪x.val, u⟫_ℝ * ⟪p, u⟫_ℝ :=
    reflection_pole_height p u x.val
  by_cases hx : x ∈ spherePreferredHalf u R
  · have hx0 : 0 ≤ ⟪x.val, u⟫_ℝ := hx
    have hheight : ⟪p, (sphereReflection u hu R x).val⟫_ℝ ≤ ⟪p, x.val⟫_ℝ := by
      nlinarith [mul_nonneg hx0 hpu]
    have hval : f (sphereReflection u hu R x) ≤ f x := hf x _ hheight
    change functionalPolarization _ _ f x = f x
    rw [functionalPolarization_pos _ _ _ hx, max_eq_left hval]
  · have hx0 : ⟪x.val, u⟫_ℝ ≤ 0 := le_of_lt (lt_of_not_ge hx)
    have hheight : ⟪p, x.val⟫_ℝ ≤ ⟪p, (sphereReflection u hu R x).val⟫_ℝ := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx0 hpu]
    have hval : f x ≤ f (sphereReflection u hu R x) := hf _ x hheight
    change functionalPolarization _ _ f x = f x
    rw [functionalPolarization_neg _ _ _ hx, min_eq_left hval]

theorem sphere_pole_fixed_iff_height_monotone (p : E) (R : ℝ)
    (f : RadiusSphere E R → ℝ) :
    SpherePoleFixed p R f ↔ SphereHeightMonotone p R f :=
  ⟨sphere_fixed_height_order p R, sphere_height_order_fixed p R⟩

end Sphere
end NumStability.HDP.Metric.Sphere.FunctionalPolarization


namespace NumStability.HDP.Metric.Sphere.NormalContinuity
open Set Filter
open scoped Topology InnerProductSpace NNReal
open NumStability.HDP.Metric.Sphere.Polarization
open NumStability.HDP.Metric.Sphere.FunctionalPolarization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual unit normals, with their induced norm topology. -/
abbrev UnitNormals (E : Type*) [NormedAddCommGroup E] := {u : E // ‖u‖ = 1}

/-- Jointly varying actual normal and actual sphere point. -/
def normalSphereReflection (R : ℝ) (u : UnitNormals E) (x : RadiusSphere E R) :
    RadiusSphere E R := sphereReflection u.val u.property R x

theorem continuous_joint_normalSphereReflection (R : ℝ) :
    Continuous (fun z : UnitNormals E × RadiusSphere E R =>
      normalSphereReflection R z.1 z.2) := by
  have hx : Continuous (fun z : UnitNormals E × RadiusSphere E R => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous (fun z : UnitNormals E × RadiusSphere E R => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous (fun z : UnitNormals E × RadiusSphere E R =>
      z.2.val - (2 * ⟪z.2.val, z.1.val⟫_ℝ) • z.1.val) :=
    hx.sub ((continuous_const.mul (hx.inner hu)).smul hu)
  exact hc.subtype_mk (fun z =>
    (reflection_norm z.1.val z.1.property z.2.val).trans z.2.property)

/-- Moving equators cause no discontinuity: at coordinate zero the actual
reflection fixes x, so the two max/min branches agree. No compactness is used. -/
theorem continuous_joint_normalPolarization (R : ℝ)
    (f : RadiusSphere E R → ℝ) (hf : Continuous f) :
    Continuous (fun z : UnitNormals E × RadiusSphere E R =>
      sphereFunctionalPolarization z.1.val z.1.property R f z.2) := by
  classical
  have hx : Continuous (fun z : UnitNormals E × RadiusSphere E R => f z.2) :=
    hf.comp continuous_snd
  have hσ : Continuous (fun z : UnitNormals E × RadiusSphere E R =>
      f (normalSphereReflection R z.1 z.2)) :=
    hf.comp (continuous_joint_normalSphereReflection R)
  have ha : Continuous (fun z : UnitNormals E × RadiusSphere E R =>
      ⟪z.2.val, z.1.val⟫_ℝ) :=
    (continuous_subtype_val.comp continuous_snd).inner
      (continuous_subtype_val.comp continuous_fst)
  have hboundary : ∀ z : UnitNormals E × RadiusSphere E R,
      (0 : ℝ) = ⟪z.2.val, z.1.val⟫_ℝ →
      max (f z.2) (f (normalSphereReflection R z.1 z.2)) =
        min (f z.2) (f (normalSphereReflection R z.1 z.2)) := by
    intro z hz
    have heq : normalSphereReflection R z.1 z.2 = z.2 :=
      sphereReflection_eq_self_of_inner_zero z.1.val z.1.property R z.2 hz.symm
    rw [heq, max_self, min_self]
  simpa only [sphereFunctionalPolarization, functionalPolarization,
    spherePreferredHalf, Set.mem_ofPred_eq, normalSphereReflection] using
    (hx.max hσ).if_le (hx.min hσ) continuous_const ha hboundary

theorem continuous_normalPolarization_at (R : ℝ)
    (f : RadiusSphere E R → ℝ) (hf : Continuous f) (x : RadiusSphere E R) :
    Continuous (fun u : UnitNormals E =>
      sphereFunctionalPolarization u.val u.property R f x) :=
  (continuous_joint_normalPolarization R f hf).comp
    (continuous_id.prodMk continuous_const)

/-- Pointwise equalities form a closed set of normals, with no unjustified
supnorm or direction-continuity assumption. -/
theorem isClosed_fixed_unitNormals (R : ℝ)
    (f : RadiusSphere E R → ℝ) (hf : Continuous f) :
    IsClosed {u : UnitNormals E |
      sphereFunctionalPolarization u.val u.property R f = f} := by
  simp only [funext_iff, ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_normalPolarization_at R f hf x) continuous_const

/-- Constructive sequence density in the closed pole-facing normal hemisphere.
Every perturbation is genuinely nonzero; normalization does not assume it.
The construction works for all nonzero p, not only unit p. -/
theorem exists_strict_normal_sequence (p : E) (hp : p ≠ 0)
    (u : UnitNormals E) (hpu : 0 ≤ ⟪p, u.val⟫_ℝ) :
    ∃ v : ℕ → UnitNormals E,
      (∀ n, 0 < ⟪p, (v n).val⟫_ℝ) ∧ Tendsto v atTop (𝓝 u) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let w : ℕ → E := fun n => u.val + ε n • p
  have hεpos (n : ℕ) : 0 < ε n := by
    exact one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  have hwpos (n : ℕ) : 0 < ⟪p, w n⟫_ℝ := by
    dsimp [w]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos hpu (mul_pos (hεpos n) hp2)
  have hwne (n : ℕ) : w n ≠ 0 := by
    intro h
    have hh := hwpos n
    rw [h, inner_zero_right] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  let v : ℕ → UnitNormals E := fun n =>
    ⟨‖w n‖⁻¹ • w n, norm_smul_inv_norm (𝕜 := ℝ) (hwne n)⟩
  have hvpos (n : ℕ) : 0 < ⟪p, (v n).val⟫_ℝ := by
    change 0 < ⟪p, ‖w n‖⁻¹ • w n⟫_ℝ
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hwne n))) (hwpos n)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : Tendsto w atTop (𝓝 u.val) := by
    have h := (tendsto_const_nhds (x := u.val)).add
      (hε.smul (tendsto_const_nhds (x := p)))
    simpa only [zero_smul, add_zero] using h
  have hwnorm : Tendsto (fun n => ‖w n‖) atTop (𝓝 (1 : ℝ)) := by
    simpa only [u.property] using hw.norm
  have hwinv : Tendsto (fun n => ‖w n‖⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa only [inv_one] using hwnorm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  refine ⟨v, hvpos, ?_⟩
  apply tendsto_subtype_rng.mpr
  simpa only [one_smul] using hwinv.smul hw

/-- Explicit density equality; at nonzero pole the strict hemisphere of unit
normals is dense in its closed hemisphere. -/
theorem closure_strict_pole_facing_normals (p : E) (hp : p ≠ 0) :
    closure {u : UnitNormals E | 0 < ⟪p, u.val⟫_ℝ} =
      {u : UnitNormals E | 0 ≤ ⟪p, u.val⟫_ℝ} := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro u hu
      exact (show 0 < ⟪p, u.val⟫_ℝ from hu).le
    · have hc : Continuous (fun u : UnitNormals E => ⟪p, u.val⟫_ℝ) :=
        continuous_const.inner continuous_subtype_val
      exact isClosed_le continuous_const hc
  · intro u hu
    rcases exists_strict_normal_sequence p hp u hu with ⟨v, hvpos, hvlim⟩
    exact mem_closure_of_tendsto hvlim (Filter.Eventually.of_forall hvpos)

/-- Strict pole-facing fixedness is deliberately a separate predicate. -/
def StrictSpherePoleFixed (p : E) (R : ℝ) (f : RadiusSphere E R → ℝ) : Prop :=
  ∀ (u : E) (hu : ‖u‖ = 1), 0 < ⟪p, u⟫_ℝ →
    sphereFunctionalPolarization u hu R f = f

/-- Actual seam closure: strict normals approximate each permitted non-strict
normal, and the fixed-normal set has already been proved closed. -/
theorem strict_fixed_implies_full_fixed (p : E) (hp : p ≠ 0) (R : ℝ)
    (f : RadiusSphere E R → ℝ) (hf : Continuous f)
    (hstrict : StrictSpherePoleFixed p R f) : SpherePoleFixed p R f := by
  intro u hu hpu
  let U : UnitNormals E := ⟨u, hu⟩
  rcases exists_strict_normal_sequence p hp U hpu with ⟨v, hvpos, hvlim⟩
  have hclosed := isClosed_fixed_unitNormals R f hf
  have hmem : U ∈ {v : UnitNormals E |
      sphereFunctionalPolarization v.val v.property R f = f} := by
    apply hclosed.mem_of_tendsto hvlim
    exact Filter.Eventually.of_forall fun n => hstrict (v n).val (v n).property (hvpos n)
  exact hmem

/-- Full fixedness immediately restricts to strict normals; with continuity and
nonzero pole the two notions are equivalent. -/
theorem strict_fixed_iff_full_fixed (p : E) (hp : p ≠ 0) (R : ℝ)
    (f : RadiusSphere E R → ℝ) (hf : Continuous f) :
    StrictSpherePoleFixed p R f ↔ SpherePoleFixed p R f := by
  constructor
  · exact strict_fixed_implies_full_fixed p hp R f hf
  · intro h u hu hpu
    exact h u hu hpu.le

/-- The prior exact classification now applies to strict fixedness, including
pairs of distinct equal-height points. No isoperimetry/convergence is assumed. -/
theorem strict_fixed_iff_height_monotone (p : E) (hp : p ≠ 0) (R : ℝ)
    (f : RadiusSphere E R → ℝ) (hf : Continuous f) :
    StrictSpherePoleFixed p R f ↔ SphereHeightMonotone p R f := by
  exact (strict_fixed_iff_full_fixed p hp R f hf).trans
    (sphere_pole_fixed_iff_height_monotone p R f)

theorem strict_fixed_equal_height (p : E) (hp : p ≠ 0) (R : ℝ)
    (f : RadiusSphere E R → ℝ) (hf : Continuous f)
    (hstrict : StrictSpherePoleFixed p R f) (x y : RadiusSphere E R)
    (hh : ⟪p, x.val⟫_ℝ = ⟪p, y.val⟫_ℝ) : f x = f y :=
  sphere_fixed_equal_height p R (strict_fixed_implies_full_fixed p hp R f hf hstrict) x y hh

/-- At p=0 strict fixedness is vacuous for every function, even a nonconstant one. -/
theorem strict_fixed_zero (R : ℝ) (f : RadiusSphere E R → ℝ) :
    StrictSpherePoleFixed (0 : E) R f := by
  intro u hu hpu
  have h : (0 : ℝ) < 0 := by simpa only [inner_zero_left] using hpu
  exact False.elim ((lt_irrefl (0 : ℝ)) h)

/-- Full zero-pole fixedness means constancy on this sphere, rather than vacuity. -/
theorem full_fixed_zero_iff_constant (R : ℝ) (f : RadiusSphere E R → ℝ) :
    SpherePoleFixed (0 : E) R f ↔ ∀ x y, f x = f y := by
  rw [sphere_pole_fixed_iff_height_monotone]
  constructor
  · intro h x y
    exact le_antisymm
      (h y x (by simpa only [inner_zero_left] using (le_rfl : (0 : ℝ) ≤ 0)))
      (h x y (by simpa only [inner_zero_left] using (le_rfl : (0 : ℝ) ≤ 0)))
  · intro h x y hh
    exact (h y x).le

/-- Concrete continuous one-dimensional counterexample to omitting p≠0. -/
def realSphereCoordinate (x : RadiusSphere ℝ 1) : ℝ := x.val

theorem zero_pole_strict_not_full :
    Continuous realSphereCoordinate ∧
    StrictSpherePoleFixed (0 : ℝ) 1 realSphereCoordinate ∧
    ¬ SpherePoleFixed (0 : ℝ) 1 realSphereCoordinate := by
  refine ⟨continuous_subtype_val, strict_fixed_zero 1 realSphereCoordinate, ?_⟩
  intro h
  have hc := (full_fixed_zero_iff_constant 1 realSphereCoordinate).1 h
  let xp : RadiusSphere ℝ 1 := ⟨1, by norm_num⟩
  let xm : RadiusSphere ℝ 1 := ⟨-1, by norm_num⟩
  have heq := hc xp xm
  change (1 : ℝ) = -1 at heq
  norm_num at heq

end NumStability.HDP.Metric.Sphere.NormalContinuity
