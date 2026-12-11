import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Euclidean mismatch hulls and coordinate recurrences

Coordinate projections, finite mismatch convex hulls, compact lifts and squared-distance estimates for splitting one coordinate.
-/

noncomputable section

namespace NumStability.HDP.Probability.ConvexDistance.Geometry

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The linear map dropping the first coordinate of a vector in `ℝⁿ⁺¹`. -/
def tail (n : ℕ) : E (n + 1) →ₗ[ℝ] E n where
  toFun z := WithLp.toLp 2 (fun i => z i.succ)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- The first coordinate of a vector in `ℝⁿ⁺¹`, as a linear functional. -/
def head (n : ℕ) : E (n + 1) →ₗ[ℝ] ℝ where
  toFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear embedding of `ℝⁿ` into `ℝⁿ⁺¹` that prepends a zero coordinate. -/
def zeroLift (n : ℕ) : E n →ₗ[ℝ] E (n + 1) where
  toFun v := WithLp.toLp 2 (Fin.cons 0 v)
  map_add' v w := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl
  map_smul' r v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl

theorem norm_sq_sum {n : ℕ} (v : E n) :
    ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq v

theorem norm_sq_split {n : ℕ} (z : E (n + 1)) :
    ‖z‖ ^ 2 = (head n z) ^ 2 + ‖tail n z‖ ^ 2 := by
  rw [norm_sq_sum, Fin.sum_univ_succ, norm_sq_sum]
  rfl

/-- The Hilbert-space inequality is proved coordinatewise, with no norm on
    an ordinary product type involved. -/
theorem norm_sq_mix_le {n : ℕ} (v w : E n) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖t • v + (1 - t) • w‖ ^ 2 ≤ t * ‖v‖ ^ 2 + (1 - t) * ‖w‖ ^ 2 := by
  simp only [norm_sq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1)) (sq_nonneg (v i - w i))
  nlinarith

theorem infDist_sq_le_norm_sq {n : ℕ} {H : Set (E n)} {z : E n}
    (hz : z ∈ H) : Metric.infDist (0 : E n) H ^ 2 ≤ ‖z‖ ^ 2 := by
  have h : Metric.infDist (0 : E n) H ≤ ‖z‖ := by
    simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E n)) hz
  have hnonneg := Metric.infDist_nonneg (x := (0 : E n)) (s := H)
  have hnorm := norm_nonneg z
  nlinarith

/-- Purely geometric recurrence. The two lifting hypotheses are finite-hull
    consequences, not probabilistic or concentration assumptions. -/
theorem infDist_sq_recursion {n : ℕ} {H : Set (E (n + 1))}
    {V W : Set (E n)} (hH : Convex ℝ H)
    (hV : IsCompact V) (hVne : V.Nonempty)
    (hW : IsCompact W) (hWne : W.Nonempty)
    (hVl : ∀ v ∈ V, ∃ u ∈ H, head n u = 0 ∧ tail n u = v)
    (hWl : ∀ w ∈ W, ∃ z ∈ H, (0 ≤ head n z ∧ head n z ≤ 1) ∧ tail n z = w)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Metric.infDist (0 : E (n + 1)) H ^ 2 ≤
      t * Metric.infDist (0 : E n) V ^ 2 +
        (1 - t) * Metric.infDist (0 : E n) W ^ 2 + (1 - t) ^ 2 := by
  obtain ⟨v, hv, hdistv⟩ := hV.exists_infDist_eq_dist hVne (0 : E n)
  obtain ⟨w, hw, hdistw⟩ := hW.exists_infDist_eq_dist hWne (0 : E n)
  have hdv : Metric.infDist (0 : E n) V = ‖v‖ := by
    simpa only [dist_zero_left] using hdistv
  have hdw : Metric.infDist (0 : E n) W = ‖w‖ := by
    simpa only [dist_zero_left] using hdistw
  obtain ⟨u, hu, hu0, hut⟩ := hVl v hv
  obtain ⟨z, hz, ⟨hz0, hz1⟩, hzt⟩ := hWl w hw
  let m : E (n + 1) := t • u + (1 - t) • z
  have hm : m ∈ H := hH hu hz ht (sub_nonneg.mpr ht1) (by ring)
  have hmh : head n m = (1 - t) * head n z := by
    simp only [m, map_add, map_smul, hu0, smul_eq_mul, mul_zero, zero_add]
  have hmt : tail n m = t • v + (1 - t) • w := by
    simp only [m, map_add, map_smul, hut, hzt]
  have hzsq : (head n z) ^ 2 ≤ 1 := by nlinarith
  have hhead : (head n m) ^ 2 ≤ (1 - t) ^ 2 := by
    rw [hmh, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.mpr hzsq)]
  have htail := norm_sq_mix_le v w ht ht1
  have hnorm : ‖m‖ ^ 2 ≤ t * ‖v‖ ^ 2 + (1 - t) * ‖w‖ ^ 2 + (1 - t) ^ 2 := by
    rw [norm_sq_split, hmt]
    linarith
  rw [hdv, hdw]
  exact (infDist_sq_le_norm_sq hm).trans hnorm

/-- The empty-fiber branch. This needs no V, zero lift, or convexity. -/
theorem infDist_sq_projection_bound {n : ℕ} {H : Set (E (n + 1))}
    {W : Set (E n)} (hW : IsCompact W) (hWne : W.Nonempty)
    (hWl : ∀ w ∈ W, ∃ z ∈ H, (0 ≤ head n z ∧ head n z ≤ 1) ∧ tail n z = w) :
    Metric.infDist (0 : E (n + 1)) H ^ 2 ≤ Metric.infDist (0 : E n) W ^ 2 + 1 := by
  obtain ⟨w, hw, hdistw⟩ := hW.exists_infDist_eq_dist hWne (0 : E n)
  have hdw : Metric.infDist (0 : E n) W = ‖w‖ := by
    simpa only [dist_zero_left] using hdistw
  obtain ⟨z, hz, ⟨hz0, hz1⟩, hzt⟩ := hWl w hw
  have hzsq : (head n z) ^ 2 ≤ 1 := by nlinarith
  have hnorm : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 + 1 := by
    rw [norm_sq_split, hzt]
    linarith
  rw [hdw]
  exact (infDist_sq_le_norm_sq hz).trans hnorm

/-- The indicator vector of the coordinates where `x` and `a` differ. -/
def mismatch {α : Type*} [DecidableEq α] {n : ℕ}
    (x a : Fin n → α) : E n :=
  WithLp.toLp 2 (fun i => if x i = a i then 0 else 1)

/-- The convex hull of the vectors `mismatch x a` for `a` in `A`. -/
def mismatchHull {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (A : Finset (Fin n → α)) : Set (E n) :=
  convexHull ℝ (mismatch x '' (↑A : Set (Fin n → α)))

/-- The convex distance from `x` to `A`: the distance from the origin to `mismatchHull x A`. -/
def convexDistance {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (A : Finset (Fin n → α)) : ℝ :=
  Metric.infDist (0 : E n) (mismatchHull x A)

end NumStability.HDP.Probability.ConvexDistance.Geometry

noncomputable section
namespace NumStability.HDP.Probability.ConvexDistance.Geometry

theorem hull_tail_lift {n : ℕ} {S : Set (E (n + 1))} {T : Set (E n)}
    (hproject : tail n '' S = T)
    (hhead : ∀ z ∈ S, 0 ≤ head n z ∧ head n z ≤ 1) :
    ∀ w ∈ convexHull ℝ T, ∃ z ∈ convexHull ℝ S,
      (0 ≤ head n z ∧ head n z ≤ 1) ∧ tail n z = w := by
  have hb : convexHull ℝ S ⊆ (head n) ⁻¹' Set.Icc (0 : ℝ) 1 :=
    convexHull_min (fun z hz => hhead z hz)
      ((convex_Icc (0 : ℝ) 1).linear_preimage (head n))
  intro w hw
  rw [← hproject, ← (tail n).image_convexHull] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  exact ⟨z, hz, hb hz, hzw⟩

theorem hull_zero_lift {n : ℕ} {S : Set (E (n + 1))} {T : Set (E n)}
    (hvertices : zeroLift n '' T ⊆ S) :
    ∀ v ∈ convexHull ℝ T, ∃ u ∈ convexHull ℝ S,
      head n u = 0 ∧ tail n u = v := by
  have hi : zeroLift n '' convexHull ℝ T ⊆ convexHull ℝ S := by
    rw [(zeroLift n).image_convexHull]
    exact convexHull_mono hvertices
  intro v hv
  refine ⟨zeroLift n v, hi ⟨v, hv, rfl⟩, rfl, ?_⟩
  ext i
  rfl

theorem mismatchHull_compact {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (A : Finset (Fin n → α)) :
    IsCompact (mismatchHull x A) :=
  (A.finite_toSet.image (mismatch x)).isCompact_convexHull ℝ

theorem mismatchHull_nonempty {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) {A : Finset (Fin n → α)} (hA : A.Nonempty) :
    (mismatchHull x A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨mismatch x a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩⟩

/-- The tuples of length `n + 1` obtained by prepending the first component of each pair in `A`
to its second component. -/
def joinedSet {α : Type*} [DecidableEq α] {n : ℕ}
    (A : Finset (α × (Fin n → α))) : Finset (Fin (n + 1) → α) :=
  A.image (fun a => Fin.cons a.1 a.2)

/-- The set of second components of the pairs in `A`. -/
def projection {α : Type*} [DecidableEq α] {n : ℕ}
    (A : Finset (α × (Fin n → α))) : Finset (Fin n → α) := A.image Prod.snd

/-- The second components of the pairs in `A` whose first component is `c`. -/
def fiber {α : Type*} [DecidableEq α] {n : ℕ}
    (c : α) (A : Finset (α × (Fin n → α))) : Finset (Fin n → α) :=
  (A.filter (fun a => a.1 = c)).image Prod.snd

theorem mismatch_tail {α : Type*} [DecidableEq α] {n : ℕ}
    (c a : α) (x b : Fin n → α) :
    tail n (mismatch (Fin.cons c x) (Fin.cons a b)) = mismatch x b := by
  ext i
  rfl

theorem mismatch_same_head {α : Type*} [DecidableEq α] {n : ℕ}
    (c : α) (x b : Fin n → α) :
    zeroLift n (mismatch x b) = mismatch (Fin.cons c x) (Fin.cons c b) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [zeroLift, mismatch]
  · rfl

theorem mismatch_head_bounds {α : Type*} [DecidableEq α] {n : ℕ}
    (c : α) (x : Fin n → α) (a : Fin (n + 1) → α) :
    0 ≤ head n (mismatch (Fin.cons c x) a) ∧
      head n (mismatch (Fin.cons c x) a) ≤ 1 := by
  change 0 ≤ (if c = a 0 then (0 : ℝ) else 1) ∧
    (if c = a 0 then (0 : ℝ) else 1) ≤ 1
  split_ifs <;> norm_num

theorem mismatch_hull_projection {α : Type*} [DecidableEq α] {n : ℕ}
    (c : α) (x : Fin n → α) (A : Finset (α × (Fin n → α))) :
    tail n '' (mismatch (Fin.cons c x) '' (↑(joinedSet A) : Set (Fin (n + 1) → α))) =
      mismatch x '' (↑(projection A) : Set (Fin n → α)) := by
  ext v
  constructor
  · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b.2, Finset.mem_image.mpr ⟨b, hb, rfl⟩, (mismatch_tail c b.1 x b.2).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨mismatch (Fin.cons c x) (Fin.cons a.1 a.2), ?_, mismatch_tail c a.1 x a.2⟩
    exact ⟨Fin.cons a.1 a.2, Finset.mem_image.mpr ⟨a, ha, rfl⟩, rfl⟩

theorem mismatch_hull_zero_vertices {α : Type*} [DecidableEq α] {n : ℕ}
    (c : α) (x : Fin n → α) (A : Finset (α × (Fin n → α))) :
    zeroLift n '' (mismatch x '' (↑(fiber c A) : Set (Fin n → α))) ⊆
      mismatch (Fin.cons c x) '' (↑(joinedSet A) : Set (Fin (n + 1) → α)) := by
  rintro u ⟨v, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨haA, hac⟩ := Finset.mem_filter.mp ha
  refine ⟨Fin.cons a.1 a.2, Finset.mem_image.mpr ⟨a, haA, rfl⟩, ?_⟩
  rw [hac]
  exact (mismatch_same_head c x a.2).symm

theorem finite_convexDistance_recursion {α : Type*} [DecidableEq α] {n : ℕ}
    (c : α) (x : Fin n → α) (A : Finset (α × (Fin n → α)))
    (hAc : (fiber c A).Nonempty) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    convexDistance (Fin.cons c x) (joinedSet A) ^ 2 ≤
      t * convexDistance x (fiber c A) ^ 2 +
        (1 - t) * convexDistance x (projection A) ^ 2 + (1 - t) ^ 2 := by
  have hB : (projection A).Nonempty := by
    obtain ⟨b, hb⟩ := hAc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a.2, Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩⟩
  apply infDist_sq_recursion
    (convex_convexHull ℝ _)
    (mismatchHull_compact x (fiber c A)) (mismatchHull_nonempty x hAc)
    (mismatchHull_compact x (projection A)) (mismatchHull_nonempty x hB)
  · exact hull_zero_lift (mismatch_hull_zero_vertices c x A)
  · apply hull_tail_lift (mismatch_hull_projection c x A)
    rintro z ⟨a, ha, rfl⟩
    exact mismatch_head_bounds c x a
  · exact ht
  · exact ht1

theorem finite_convexDistance_projection_bound {α : Type*} [DecidableEq α] {n : ℕ}
    (c : α) (x : Fin n → α) (A : Finset (α × (Fin n → α)))
    (hA : A.Nonempty) :
    convexDistance (Fin.cons c x) (joinedSet A) ^ 2 ≤
      convexDistance x (projection A) ^ 2 + 1 := by
  have hB : (projection A).Nonempty := hA.image Prod.snd
  apply infDist_sq_projection_bound
    (mismatchHull_compact x (projection A)) (mismatchHull_nonempty x hB)
  apply hull_tail_lift (mismatch_hull_projection c x A)
  rintro z ⟨a, ha, rfl⟩
  exact mismatch_head_bounds c x a

end NumStability.HDP.Probability.ConvexDistance.Geometry
