import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Choose

/-!
# Gluing local almost-everywhere constants

Positive measure of nonempty open overlaps forces agreement of local
almost-everywhere constants. The chosen values form a locally constant
function. On a compact preconnected space they agree globally, and a finite
open subcover glues the local almost-everywhere equalities.

The results use the existing topology and measure, allow arbitrary codomains,
and apply to singleton spaces. Openness measurability is needed only when
shrinking arbitrary neighborhoods in the final gluing theorem.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace NumStability.MeasureTheory.Function.LocalAEConstant

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X) [Measure.IsOpenPosMeasure μ]

/-- Two actual local almost-everywhere constants agree on every nonempty open overlap. -/
theorem eq_of_ae_const_on_open_overlap (f : X → Y) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) {p : X} (hpU : p ∈ U) (hpV : p ∈ V)
    {a b : Y} (ha : ∀ᵐ x ∂μ.restrict U, f x = a)
    (hb : ∀ᵐ x ∂μ.restrict V, f x = b) : a = b := by
  classical
  by_contra hab
  have havoid : ∀ᵐ x ∂μ, x ∉ U ∩ V := by
    filter_upwards [ae_imp_of_ae_restrict ha, ae_imp_of_ae_restrict hb] with x hxU hxV
    intro hx
    exact hab ((hxU hx.1).symm.trans (hxV hx.2))
  have hz : μ (U ∩ V) = 0 := by
    simpa only [not_not] using! (ae_iff.mp havoid)
  exact ((hU.inter hV).measure_ne_zero μ ⟨p, hpU, hpV⟩) hz

/-- Values chosen from actual open local constant representations are locally constant. -/
theorem isLocallyConstant_of_ae_on_open_cover (f : X → Y)
    (U : X → Set X) (c : X → Y) (hU : ∀ x, IsOpen (U x))
    (hxU : ∀ x, x ∈ U x) (hc : ∀ x, ∀ᵐ y ∂μ.restrict (U x), f y = c x) :
    IsLocallyConstant c := by
  apply (IsLocallyConstant.iff_exists_open c).mpr
  intro x
  refine ⟨U x, hU x, hxU x, ?_⟩
  intro y hy
  exact eq_of_ae_const_on_open_overlap μ f (hU y) (hU x) (hxU y) hy (hc y) (hc x)

/-- On a compact preconnected full-support space, actual local AE constancy on
neighborhoods yields one global AE constant. Compactness, rather than an
uncountable intersection of full-measure sets, supplies the final AE gluing. -/
theorem exists_ae_const_of_locally_ae_const [OpensMeasurableSpace X]
    [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (f : X → Y)
    (hlocal : ∀ x : X, ∃ K : Set X, K ∈ 𝓝 x ∧
      ∃ c : Y, ∀ᵐ y ∂μ.restrict K, f y = c) :
    ∃ c : Y, ∀ᵐ y ∂μ, f y = c := by
  classical
  have hopen : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ c : Y, ∀ᵐ y ∂μ.restrict U, f y = c := by
    intro x
    obtain ⟨K, hK, c, hc⟩ := hlocal x
    obtain ⟨U, hUK, hU, hxU⟩ := mem_nhds_iff.mp hK
    refine ⟨U, hU, hxU, c, (ae_restrict_iff' hU.measurableSet).mpr ?_⟩
    exact (ae_imp_of_ae_restrict hc).mono fun y hy hyU => hy (hUK hyU)
  choose U hU hxU c hc using hopen
  have hlc : IsLocallyConstant c :=
    isLocallyConstant_of_ae_on_open_cover μ f U c hU hxU hc
  let x₀ : X := Classical.arbitrary X
  refine ⟨c x₀, ?_⟩
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, U x := by
    intro x _hx
    exact mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hall : ∀ᵐ y ∂μ, ∀ i : t, y ∈ U i → f y = c i :=
    ae_all_iff.mpr (fun i : t => ae_imp_of_ae_restrict (hc i))
  filter_upwards [hall] with y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ y))
  obtain ⟨hit, hyi⟩ := mem_iUnion.mp hi
  exact (hy ⟨i, hit⟩ hyi).trans (hlc.apply_eq_of_preconnectedSpace i x₀)

end NumStability.MeasureTheory.Function.LocalAEConstant
