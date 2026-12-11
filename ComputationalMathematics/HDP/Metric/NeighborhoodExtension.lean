import ComputationalMathematics.HDP.Metric.Neighborhood
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Extending measurable neighborhood comparisons to outer measures

Closure approximation preserves actual distance witnesses at every strictly
larger radius. A countable rational union then transfers measurable-set
comparisons to arbitrary subsets whenever the reference neighborhood has
no additional boundary mass at the target radius.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace NumStability.HDP.Metric.NeighborhoodExtension

/-- Closure points can be replaced by actual witnesses in the original set at a larger radius. -/
theorem closure_neighborhood_subset_larger {X : Type*} [PseudoMetricSpace X]
    (A : Set X) {s t : ℝ} (hst : s < t) :
    closedRadiusNeighborhood (closure A) s ⊆ closedRadiusNeighborhood A t := by
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨a, ha, hya⟩ := Metric.mem_closure_iff.mp hy (t-s) (sub_pos.mpr hst)
  refine ⟨a, ha, ?_⟩
  have htriangle := dist_triangle x y a
  linarith

/-- Strict witnessed neighborhoods are the increasing union of rational closed witnessed neighborhoods below their radius. -/
theorem open_neighborhood_eq_rational_union {X : Type*} [PseudoMetricSpace X]
    (H : Set X) (t : ℝ) :
    {x | ∃ y ∈ H, dist x y < t} =
      ⋃ q : {q : ℚ // (q : ℝ) < t}, closedRadiusNeighborhood H (q.val : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxy
    exact mem_iUnion.mpr ⟨⟨q, hq2⟩, y, hy, hq1.le⟩
  · intro hx
    obtain ⟨q, y, hy, hxy⟩ := mem_iUnion.mp hx
    exact ⟨y, hy, hxy.trans_lt q.property⟩

/-- A measurable-set neighborhood comparison extends to every subset at each
radius where the reference neighborhood has no extra boundary mass. The
comparison itself remains an explicit hypothesis. -/
theorem all_set_comparison_of_measurable_comparison
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (H : Set X) (a : ℝ≥0∞)
    (hcomparison : ∀ B : Set X, MeasurableSet B → a ≤ μ B →
      ∀ s : ℝ, 0 ≤ s →
        μ (closedRadiusNeighborhood H s) ≤ μ (closedRadiusNeighborhood B s))
    (A : Set X) (hA : a ≤ μ A) (t : ℝ)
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
  rw [hboundary, open_neighborhood_eq_rational_union]
  change μ (⋃ q : I, F q) ≤ _
  rw [hdir.measure_iUnion]
  apply iSup_le
  intro q
  by_cases hq : 0 ≤ (q.val : ℝ)
  · exact (hcomparison (closure A) isClosed_closure.measurableSet
      (hA.trans (measure_mono subset_closure)) q.val hq).trans
        (measure_mono (closure_neighborhood_subset_larger A q.property))
  · have hempty : closedRadiusNeighborhood H (q.val : ℝ) = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨y, _, hxy⟩
      exact hq (dist_nonneg.trans hxy)
    change μ (closedRadiusNeighborhood H (q.val : ℝ)) ≤ _
    rw [hempty, measure_empty]
    exact bot_le

end NumStability.HDP.Metric.NeighborhoodExtension
