import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Literal closed-radius neighborhoods

The neighborhood keeps an actual point of the original set as a distance
witness. It therefore differs from the infimum-distance closed thickening
for nonclosed sets, including at radius zero.
-/

open scoped NNReal

namespace NumStability.HDP.Metric

variable {α : Type*}

section PseudoMetric

variable [PseudoMetricSpace α]

/-- Points within distance at most `r` of an actual point of `A`.
The radius is real; a negative radius gives the empty set. -/
def closedRadiusNeighborhood (A : Set α) (r : ℝ) : Set α :=
  {x | ∃ y ∈ A, dist x y ≤ r}

/-- Membership preserves an actual witness in the original set. -/
theorem mem_closedRadiusNeighborhood {A : Set α} {r : ℝ} {x : α} :
    x ∈ closedRadiusNeighborhood A r ↔ ∃ y ∈ A, dist x y ≤ r :=
  Iff.rfl

/-- The literal neighborhood of the empty set is empty at every real radius. -/
@[simp] theorem closedRadiusNeighborhood_empty (r : ℝ) :
    closedRadiusNeighborhood (∅ : Set α) r = ∅ := by
  ext x
  simp [closedRadiusNeighborhood]

/-- A negative radius permits no distance witness. -/
theorem closedRadiusNeighborhood_eq_empty_of_neg (A : Set α) {r : ℝ}
    (hr : r < 0) : closedRadiusNeighborhood A r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rcases hx with ⟨y, _hy, hxy⟩
  exact (not_le_of_gt hr) (dist_nonneg.trans hxy)

/-- At nonnegative radius every set point supplies its own witness. -/
theorem subset_closedRadiusNeighborhood (A : Set α) {r : ℝ} (hr : 0 ≤ r) :
    A ⊆ closedRadiusNeighborhood A r := by
  intro x hx
  exact ⟨x, hx, by simpa only [dist_self] using hr⟩

/-- Enlarging the radius preserves every original witness. -/
theorem closedRadiusNeighborhood_mono_radius (A : Set α) {r s : ℝ}
    (hrs : r ≤ s) : closedRadiusNeighborhood A r ⊆ closedRadiusNeighborhood A s := by
  intro x hx
  rcases hx with ⟨y, hy, hxy⟩
  exact ⟨y, hy, hxy.trans hrs⟩

/-- Enlarging the center set preserves every original witness. -/
theorem closedRadiusNeighborhood_mono_set {A B : Set α} (hAB : A ⊆ B) (r : ℝ) :
    closedRadiusNeighborhood A r ⊆ closedRadiusNeighborhood B r := by
  intro x hx
  rcases hx with ⟨y, hy, hxy⟩
  exact ⟨y, hAB hy, hxy⟩

/-- The exact closed-ball union uses centers in `A`, without replacing `A`
by its closure. No radius-sign or closedness hypothesis is required. -/
theorem closedRadiusNeighborhood_eq_iUnion_closedBall (A : Set α) (r : ℝ) :
    closedRadiusNeighborhood A r = ⋃ y ∈ A, _root_.Metric.closedBall y r := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hxy⟩
  · intro hx
    rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
    exact ⟨y, hy, hxy⟩

/-- A singleton neighborhood is the ordinary closed metric ball. -/
@[simp] theorem closedRadiusNeighborhood_singleton (y : α) (r : ℝ) :
    closedRadiusNeighborhood ({y} : Set α) r = _root_.Metric.closedBall y r := by
  ext x
  simp [closedRadiusNeighborhood, _root_.Metric.mem_closedBall]

/-- Every actual witness also bounds the infimum distance to the set.
The converse requires an attainment argument and is not asserted here. -/
theorem closedRadiusNeighborhood_subset_cthickening (A : Set α) (r : ℝ) :
    closedRadiusNeighborhood A r ⊆ _root_.Metric.cthickening r A := by
  intro x hx
  rcases hx with ⟨y, hy, hxy⟩
  exact _root_.Metric.mem_cthickening_of_dist_le x y r A hy hxy

/-- Compactness supplies nearest points, so at a nonnegative radius the
literal neighborhood equals the infimum-distance closed thickening.
The imported compact-set theorem includes the empty-set case. -/
theorem closedRadiusNeighborhood_eq_cthickening_of_isCompact {A : Set α}
    (hA : IsCompact A) {r : ℝ} (hr : 0 ≤ r) :
    closedRadiusNeighborhood A r = _root_.Metric.cthickening r A := by
  rw [closedRadiusNeighborhood_eq_iUnion_closedBall]
  exact (hA.cthickening_eq_biUnion_closedBall hr).symm

/-- The literal neighborhood of a sublevel of an `L`-Lipschitz real function
lies in the sublevel raised by `(L : ℝ) * r`.
This holds for every real radius, including negative radii with empty
neighborhoods, and uses no geometric concentration premise. -/
theorem closedRadiusNeighborhood_sublevel_subset {f : α → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (M r : ℝ) :
    closedRadiusNeighborhood {x | f x ≤ M} r ⊆ {x | f x ≤ M + (L : ℝ) * r} := by
  intro x hx
  rcases hx with ⟨y, hy, hxy⟩
  change f x ≤ M + (L : ℝ) * r
  calc
    f x ≤ f y + (L : ℝ) * dist x y := hf.le_add_mul x y
    _ ≤ M + (L : ℝ) * r :=
      add_le_add hy (mul_le_mul_of_nonneg_left hxy L.2)

/-- The contraction case of the Lipschitz sublevel inclusion. -/
theorem closedRadiusNeighborhood_sublevel_subset_of_one_lipschitz {f : α → ℝ}
    (hf : LipschitzWith 1 f) (M r : ℝ) :
    closedRadiusNeighborhood {x | f x ≤ M} r ⊆ {x | f x ≤ M + r} := by
  simpa only [NNReal.coe_one, one_mul] using
    closedRadiusNeighborhood_sublevel_subset hf M r

end PseudoMetric

section Metric

variable [MetricSpace α]

/-- Radius zero recovers the original set in a metric space. In a
pseudometric space the analogous set can contain other zero-distance points. -/
@[simp] theorem closedRadiusNeighborhood_zero (A : Set α) :
    closedRadiusNeighborhood A 0 = A := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h : x = y := dist_eq_zero.mp (le_antisymm hxy dist_nonneg)
    subst y
    exact hy
  · intro hx
    exact ⟨x, hx, by simp only [dist_self, le_refl]⟩

end Metric

end NumStability.HDP.Metric
