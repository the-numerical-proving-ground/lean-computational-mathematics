import ComputationalMathematics.Geometry.Manifold.FiniteModelUnitTangentCompactness
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Actual compact metric differential bounds and localized chart producers

This is an analytic prerequisite for regularity of the actual
minimizing metric segment, rather than another property of local ODE curves.
The actual tangent-map theorem proves joint continuity of an actual smooth
map's differential on the EXISTING tangent total space. Actual proved compact
metric-unit tangents give a finite bound. Genuine metric normalization extends
it to every tangent vector, using the actual metric quadratic expression and
no installed tangent norm. A genuine smooth bump produces a global smooth map
which equals the existing chart near its center and has that derived bound.

The next step is the genuine path-integral Lipschitz bound for these actual
maps, hence local Euclidean Lipschitz coordinates for the actual metric segment.
Pinned Rademacher can then supply almost-everywhere coordinate derivatives;
weak first variation/Euler--Lagrange and smooth minimizer regularity remain
separate obligations. None of these missing conclusions is assumed here.
Original model norms/atlas/tangents and all finite dimensions including zero
are retained. The compact unit bound also handles an empty unit set honestly.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.RiemannianSmoothDifferentialBound

open FiniteModelRicciLowerInfimum FiniteModelUnitTangentCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The actual differential evaluated on the actual tangent total space,
with its result viewed in the UNCHANGED target model norm. -/
def tangentDifferential (f : M → F)
    (z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) : F :=
  (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f z.proj : E →L[ℝ] F) z.2

set_option backward.isDefEq.respectTransparency false in
/-- Joint differential continuity is derived from the genuine bundled tangent
map and the actual model tangent homeomorphism, not assumed from sectionwise
continuity or a raw moving mfderiv expression. -/
theorem tangentDifferential_continuous (f : M → F)
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f) :
    Continuous (tangentDifferential (E := E) (M := M) (F := F) f) := by
  have ht : Continuous (tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, F)) f) :=
    hf.continuous_tangentMap (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (by simp)
  have h : Continuous (fun z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p) =>
      ((tangentBundleModelSpaceHomeomorph (𝓘(ℝ, F)))
        (tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, F)) f z)).2) := continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph (𝓘(ℝ, F))).continuous_toFun.comp ht)
  exact h

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual compact metric-unit tangents yield a finite global differential
bound for every actual smooth map. The bound is derived, including empty-unit
zero-dimensional cases, and is stated using the original model target norm. -/
theorem exists_differential_bound (f : M → F)
    (hf : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f) :
    ∃ C > (0 : ℝ), ∀ (p : M) (v : E),
      @norm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f p : E →L[ℝ] F) v) ≤
        C * Real.sqrt (g.inner p v v) := by
  have hnorm : Continuous (fun z : TotalSpace E (fun p : M => TangentSpace (𝓘(ℝ, E)) p) =>
      @norm F _ (tangentDifferential (E := E) (M := M) (F := F) f z)) :=
    (tangentDifferential_continuous (E := E) (M := M) (F := F) f hf).norm
  obtain ⟨B, hB⟩ := (metricUnitTangents_isCompact g).bddAbove_image hnorm.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), ?_⟩
  intro p v
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, norm_zero, Real.sqrt_zero, mul_zero, le_refl]
  let s : ℝ := Real.sqrt (g.inner p v v)
  have hs : 0 < s := Real.sqrt_pos.2 (g.pos p v hv)
  have hu : g.inner p (s⁻¹ • v) (s⁻¹ • v) = 1 := metric_unit_normalize g p v hv
  have hunit : (TotalSpace.mk' E p (s⁻¹ • v)) ∈ metricUnitTangents g := hu
  have hbound : @norm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f p : E →L[ℝ] F) (s⁻¹ • v)) ≤ max B 1 :=
    (hB ⟨TotalSpace.mk' E p (s⁻¹ • v), hunit, rfl⟩).trans (le_max_left B 1)
  have hscale : @norm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f p : E →L[ℝ] F) (s⁻¹ • v)) =
      s⁻¹ * @norm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f p : E →L[ℝ] F) v) := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  rw [hscale] at hbound
  calc
    _ = s * (s⁻¹ * @norm F _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f p : E →L[ℝ] F) v)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    _ ≤ s * max B 1 := mul_le_mul_of_nonneg_left hbound hs.le
    _ = _ := mul_comm _ _

/-- A genuine global smooth bump truncates the existing chart, without
assuming extension of chart coordinates across the chart boundary. -/
def localizedChart (p : M) (q : M) : E :=
  let φ : SmoothBumpFunction (𝓘(ℝ, E)) p := Classical.choice inferInstance
  φ q • (chartAt E p) q

omit [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- The true bump-support theorem derives global smoothness of the actual
localized chart; the raw chart is used only on its genuine source. -/
theorem localizedChart_contMDiff (p : M) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (localizedChart (E := E) (M := M) p) := by
  let φ : SmoothBumpFunction (𝓘(ℝ, E)) p := Classical.choice inferInstance
  exact φ.contMDiff_smul (g := (chartAt E p : M → E))
    (contMDiffOn_chart (I := 𝓘(ℝ, E)))

omit [CompactSpace M] [T2Space M] [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- The actual localized chart equals the original chart on an actual
neighborhood, by the genuine bump's plateau, rather than a supplied extension. -/
theorem localizedChart_eventuallyEq (p : M) :
    localizedChart (E := E) (M := M) p =ᶠ[𝓝 p] (chartAt E p) := by
  let φ : SmoothBumpFunction (𝓘(ℝ, E)) p := Classical.choice inferInstance
  filter_upwards [φ.eventuallyEq_one] with q hq
  change φ q • (chartAt E p) q = (chartAt E p) q
  simp only [hq, Pi.one_apply, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Actual compact smooth metric and chart data produce a global smooth map
which equals the original chart locally AND has the genuine metric differential
bound. No Lipschitz, geodesic or minimizer-regularity profile is supplied. -/
theorem exists_localChartMap_bound (p : M) :
    ∃ f : M → E, ∃ C > (0 : ℝ),
      ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ f ∧
      f =ᶠ[𝓝 p] (chartAt E p) ∧
      ∀ (q : M) (v : E),
        @norm E _ ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) f q : E →L[ℝ] E) v) ≤
          C * Real.sqrt (g.inner q v v) := by
  obtain ⟨C, hC, hbound⟩ := exists_differential_bound g (localizedChart (E := E) (M := M) p)
    (localizedChart_contMDiff (E := E) (M := M) p)
  exact ⟨localizedChart (E := E) (M := M) p, C, hC, localizedChart_contMDiff (E := E) (M := M) p,
    localizedChart_eventuallyEq (E := E) (M := M) p, hbound⟩

end NumStability.Geometry.Manifold.RiemannianSmoothDifferentialBound
