import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Intrinsic observables and ambient representatives

Extend scalar observables arbitrarily off a set while preserving intrinsic convexity, restricted regularity, almost-everywhere evaluation and compact-domain integrability.
-/

noncomputable section
open scoped NNReal
open MeasureTheory

namespace NumStability.HDP.Metric.IntrinsicDomainExtension

variable {E : Type*}

/-- An arbitrary off-domain representative; all regularity results below are
    explicitly restricted to D. -/
def extendOnD {D : Set E} (f : D → ℝ) (x : E) : ℝ := by
  classical
  exact if hx : x ∈ D then f ⟨x, hx⟩ else 0

@[simp] theorem extendOnD_coe {D : Set E} (f : D → ℝ) (x : D) :
    extendOnD f (x : E) = f x := by
  classical
  simp [extendOnD, x.property]

theorem extendOnD_of_mem {D : Set E} (f : D → ℝ) {x : E} (hx : x ∈ D) :
    extendOnD f x = f ⟨x, hx⟩ := by
  classical
  simp [extendOnD, hx]

@[simp] theorem extendOnD_restrict {D : Set E} (f : D → ℝ) :
    D.domRestrict (extendOnD f) = f := by
  funext x
  exact extendOnD_coe f x

theorem extendOnD_comp_intrinsic {D : Set E} {Ω : Type*} (f : D → ℝ)
    (R : Ω → D) : (fun ω => extendOnD f (R ω : E)) = fun ω => f (R ω) := by
  funext ω
  exact extendOnD_coe f (R ω)

section Normed
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Intrinsic convexity with the actual ambient convex-combination equation. -/
def IntrinsicConvexOn (D : Set E) (f : D → ℝ) : Prop :=
  ∀ (x y z : D) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    (z : E) = a • (x : E) + b • (y : E) →
      f z ≤ a * f x + b * f y

theorem convexOn_extendOnD {D : Set E} {f : D → ℝ}
    (hD : Convex ℝ D) (hf : IntrinsicConvexOn D f) :
    ConvexOn ℝ D (extendOnD f) := by
  classical
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ D := hD hx hy ha hb hab
  have h := hf ⟨x, hx⟩ ⟨y, hy⟩ ⟨a • x + b • y, hz⟩ a b ha hb hab rfl
  simpa only [extendOnD_of_mem f hz, extendOnD_of_mem f hx,
    extendOnD_of_mem f hy, smul_eq_mul] using h

theorem intrinsicConvexOn_of_convexOn_extendOnD {D : Set E} {f : D → ℝ}
    (hf : ConvexOn ℝ D (extendOnD f)) : IntrinsicConvexOn D f := by
  intro x y z a b ha hb hab hz
  have h := hf.2 x.property y.property ha hb hab
  rw [← hz] at h
  simpa only [extendOnD_coe, smul_eq_mul] using h

omit [NormedSpace ℝ E] in
theorem lipschitzOnWith_extendOnD {D : Set E} {f : D → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzOnWith L (extendOnD f) D := by
  apply lipschitzOnWith_iff_restrict.mpr
  simpa only [extendOnD_restrict] using hf

omit [NormedSpace ℝ E] in
theorem continuousOn_extendOnD {D : Set E} {f : D → ℝ}
    (hf : Continuous f) : ContinuousOn (extendOnD f) D := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  simpa only [extendOnD_restrict] using hf

omit [NormedSpace ℝ E] in
theorem lipschitzOnWith_extendOnD_iff {D : Set E} {f : D → ℝ} {L : ℝ≥0} :
    LipschitzOnWith L (extendOnD f) D ↔ LipschitzWith L f := by
  rw [lipschitzOnWith_iff_restrict, extendOnD_restrict]

end Normed

section AlmostEverywhere
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Any intrinsic representative agreeing with an ambient random vector gives
    exactly the same scalar function almost everywhere. -/
theorem extendOnD_comp_ae_eq {D : Set E} (f : D → ℝ)
    {Z : Ω → E} {R : Ω → D} (hR : (fun ω => (R ω : E)) =ᵐ[μ] Z) :
    (fun ω => extendOnD f (Z ω)) =ᵐ[μ] (fun ω => f (R ω)) := by
  filter_upwards [hR] with ω hω
  rw [← hω, extendOnD_coe]

end AlmostEverywhere

section CompactIntegrability
variable [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A continuous intrinsic scalar function on a compact domain is integrable
    along every measurable intrinsic random vector under a finite measure. -/
theorem integrable_comp_of_compact_domain {D : Set E} {f : D → ℝ}
    (hD : IsCompact D) (hf : Continuous f) {R : Ω → D} (hR : Measurable R) :
    Integrable (fun ω => f (R ω)) μ := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply Integrable.of_bound (hf.measurable.comp hR).aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun ω => hC (R ω) (Set.mem_univ _)

end CompactIntegrability

end NumStability.HDP.Metric.IntrinsicDomainExtension
