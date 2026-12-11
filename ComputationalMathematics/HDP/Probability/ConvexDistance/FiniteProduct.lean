import ComputationalMathematics.HDP.Probability.ConvexDistance.ExponentialStep
import ComputationalMathematics.HDP.Probability.ConvexDistance.Geometry
import ComputationalMathematics.HDP.Probability.ConvexDistance.ProductWeights
import ComputationalMathematics.HDP.Probability.ConvexDistance.ScalarOptimization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Convex-distance moments on finite products

The exponential-square moment of the actual mismatch convex distance under normalized finite product weights.
-/

noncomputable section

namespace NumStability.HDP.Probability.ConvexDistance.FiniteProduct

open scoped BigOperators
open NumStability.HDP.Probability.ConvexDistance.Geometry NumStability.HDP.Probability.ConvexDistance.ProductWeights

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The equivalence splitting a tuple of length `n + 1` into its first entry and its tail. -/
def headTailEquiv (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun x := (x 0, fun i => x i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  right_inv z := rfl

omit [Fintype α] [DecidableEq α] in
theorem cons_head_tail {n : ℕ} (x : Fin (n + 1) → α) :
    Fin.cons (x 0) (fun i => x i.succ) = x :=
  (headTailEquiv n).left_inv x

omit [DecidableEq α] in
theorem sum_head_tail {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    (∑ x, f x) = ∑ c : α, ∑ x : Fin n → α, f (Fin.cons c x) := by
  calc
    (∑ x, f x) = ∑ z : α × (Fin n → α), f ((headTailEquiv n).symm z) :=
      Fintype.sum_equiv (headTailEquiv n) f
        (fun z => f ((headTailEquiv n).symm z))
        (fun x => by
          rw [Equiv.symm_apply_apply])
    _ = ∑ c : α, ∑ x : Fin n → α, f (Fin.cons c x) := by
      rw [Fintype.sum_prod_type]
      rfl

omit [Fintype α] in
theorem joined_splitSet {n : ℕ} (A : Finset (Fin (n + 1) → α)) :
    joinedSet (A.image (headTailEquiv n)) = A := by
  unfold joinedSet
  rw [Finset.image_image]
  have hfun : (fun x : Fin (n + 1) → α =>
      Fin.cons ((headTailEquiv n) x).1 ((headTailEquiv n) x).2) = id := by
    funext x
    exact cons_head_tail x
  change Finset.image (fun x : Fin (n + 1) → α =>
    Fin.cons ((headTailEquiv n) x).1 ((headTailEquiv n) x).2) A = A
  rw [hfun, Finset.image_id]

theorem productFiber_eq_geometryFiber {n : ℕ}
    (c : α) (S : Finset (α × (Fin n → α))) :
    NumStability.HDP.Probability.ConvexDistance.ProductWeights.fiber c S = NumStability.HDP.Probability.ConvexDistance.Geometry.fiber c S := by
  ext x
  constructor
  · intro hx
    have hcx : (c, x) ∈ S := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr
      ⟨(c, x), Finset.mem_filter.mpr ⟨hcx, rfl⟩, rfl⟩
  · intro hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    obtain ⟨hzS, hzc⟩ := Finset.mem_filter.mp hz
    have hzpair : z = (c, x) := Prod.ext hzc hzx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ x, ?_⟩
    simpa only [hzpair] using hzS

omit [Fintype α] in
theorem mass_split_coordinates {n : ℕ}
    (w : Fin (n + 1) → α → ℝ) (A : Finset (Fin (n + 1) → α)) :
    mass (productWeight w) A =
      mass (fun z : α × (Fin n → α) =>
        w 0 z.1 * productWeight (fun i => w i.succ) z.2)
        (A.image (headTailEquiv n)) := by
  unfold mass
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    simpa only [cons_head_tail] using!
      (productWeight_cons w (x 0) (fun i => x i.succ))
  · exact (headTailEquiv n).injective.injOn

omit [Fintype α] in
theorem convexDistance_eq_zero_of_mem {n : ℕ}
    {A : Finset (Fin n → α)} {x : Fin n → α} (hx : x ∈ A) :
    convexDistance x A = 0 := by
  apply Metric.infDist_zero_of_mem
  apply subset_convexHull ℝ
  refine ⟨x, hx, ?_⟩
  ext i
  simp [mismatch]

/-- Talagrand's convex-distance exponential moment on a finite product.
    The induction is on the actual number of coordinates. -/
theorem finite_product_convexDistance_moment :
    ∀ (n : ℕ) (w : Fin n → α → ℝ),
      (∀ i a, 0 ≤ w i a) → (∀ i, (∑ a, w i a) = 1) →
      ∀ A : Finset (Fin n → α), 0 < mass (productWeight w) A →
        (∑ x : Fin n → α,
          productWeight w x * Real.exp (convexDistance x A ^ 2 / 4)) ≤
            1 / mass (productWeight w) A := by
  intro n
  induction n with
  | zero =>
      intro w hw hw1 A hApos
      obtain ⟨a, ha⟩ := nonempty_of_mass_pos hApos
      have hmem : ∀ x : Fin 0 → α, x ∈ A := by
        intro x
        have hxa : x = a := Subsingleton.elim x a
        simpa only [hxa] using ha
      have hAuniv : A = Finset.univ := Finset.eq_univ_iff_forall.mpr hmem
      have hdist : ∀ x : Fin 0 → α, convexDistance x A = 0 :=
        fun x => convexDistance_eq_zero_of_mem (hmem x)
      have hmass : mass (productWeight w) A = 1 := by
        rw [hAuniv]
        exact productWeight_sum w hw1
      calc
        (∑ x : Fin 0 → α,
          productWeight w x * Real.exp (convexDistance x A ^ 2 / 4)) =
            ∑ x : Fin 0 → α, productWeight w x := by simp only [hdist]; simp
        _ = 1 := productWeight_sum w hw1
        _ ≤ 1 / mass (productWeight w) A := by rw [hmass]; norm_num
  | succ n ih =>
      intro w hw hw1 A hApos
      let wt : Fin n → α → ℝ := fun i => w i.succ
      let v : (Fin n → α) → ℝ := productWeight wt
      let S : Finset (α × (Fin n → α)) := A.image (headTailEquiv n)
      let pA : ℝ := mass (productWeight w) A
      let pB : ℝ := mass v (NumStability.HDP.Probability.ConvexDistance.Geometry.projection S)
      let r : α → ℝ := fun c => mass v (NumStability.HDP.Probability.ConvexDistance.Geometry.fiber c S)
      have hwt : ∀ i a, 0 ≤ wt i a := fun i a => hw i.succ a
      have hwt1 : ∀ i, (∑ a, wt i a) = 1 := fun i => hw1 i.succ
      have hv : ∀ x, 0 ≤ v x := productWeight_nonneg hwt
      have hr0 : ∀ c, 0 ≤ r c := fun c => mass_nonneg hv _
      have hrB : ∀ c, r c ≤ pB := by
        intro c
        change mass v (NumStability.HDP.Probability.ConvexDistance.Geometry.fiber c S) ≤
          mass v (NumStability.HDP.Probability.ConvexDistance.Geometry.projection S)
        rw [← productFiber_eq_geometryFiber c S]
        exact fiber_mass_le_projection hv c S
      have hmass : (∑ c : α, w 0 c * r c) = pA := by
        calc
          (∑ c : α, w 0 c * r c) =
              mass (fun z : α × (Fin n → α) => w 0 z.1 * v z.2) S := by
            simpa only [productFiber_eq_geometryFiber] using
              (mass_product_split (w 0) v S).symm
          _ = pA := (mass_split_coordinates w A).symm
      have hpAle : pA ≤ pB := by
        calc
          pA = ∑ c : α, w 0 c * r c := hmass.symm
          _ ≤ ∑ c : α, w 0 c * pB :=
            Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hrB c) (hw 0 c)
          _ = pB := by rw [← Finset.sum_mul, hw1 0, one_mul]
      have hpB : 0 < pB := lt_of_lt_of_le hApos hpAle
      have hSne : S.Nonempty :=
        (nonempty_of_mass_pos hApos).image (headTailEquiv n)
      let X : α → (Fin n → α) → ℝ :=
        fun c x => convexDistance (Fin.cons c x) A ^ 2 / 4
      let F : α → (Fin n → α) → ℝ :=
        fun c x => convexDistance x (NumStability.HDP.Probability.ConvexDistance.Geometry.fiber c S) ^ 2 / 4
      let B : (Fin n → α) → ℝ :=
        fun x => convexDistance x (NumStability.HDP.Probability.ConvexDistance.Geometry.projection S) ^ 2 / 4
      have hF : ∀ c ∈ (Finset.univ : Finset α), 0 < r c →
          (∑ x ∈ (Finset.univ : Finset (Fin n → α)),
            v x * Real.exp (F c x)) ≤ 1 / r c := by
        intro c hc hrc
        exact ih wt hwt hwt1 (NumStability.HDP.Probability.ConvexDistance.Geometry.fiber c S) hrc
      have hB : (∑ x ∈ (Finset.univ : Finset (Fin n → α)),
          v x * Real.exp (B x)) ≤ 1 / pB :=
        ih wt hwt hwt1 (NumStability.HDP.Probability.ConvexDistance.Geometry.projection S) hpB
      have hgeom : ∀ c ∈ (Finset.univ : Finset α), 0 < r c →
          ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          ∀ x ∈ (Finset.univ : Finset (Fin n → α)),
            X c x ≤ a * F c x + (1 - a) * B x + (1 - a) ^ 2 / 4 := by
        intro c hc hrc a ha0 ha1 x hx
        have h := finite_convexDistance_recursion c x S
          (nonempty_of_mass_pos hrc) ha0 ha1
        have hjoin : joinedSet S = A := joined_splitSet A
        rw [hjoin] at h
        dsimp [X, F, B]
        nlinarith
      have hprojGeom : ∀ c ∈ (Finset.univ : Finset α),
          ∀ x ∈ (Finset.univ : Finset (Fin n → α)), X c x ≤ B x + 1 / 4 := by
        intro c hc x hx
        have h := finite_convexDistance_projection_bound c x S hSne
        have hjoin : joinedSet S = A := joined_splitSet A
        rw [hjoin] at h
        dsimp [X, B]
        nlinarith
      have hstep := NumStability.HDP.Probability.ConvexDistance.ExponentialStep.finite_product_one_step
        NumStability.HDP.Probability.ConvexDistance.ScalarOptimization.exists_scalar_optimizer
        (Finset.univ : Finset (Fin n → α)) (Finset.univ : Finset α)
        v (w 0) r X F B pA pB
        (fun x hx => hv x) (fun c hc => hw 0 c) (hw1 0)
        (fun c hc => hr0 c) (fun c hc => hrB c) hApos hpB hmass
        hF hB hgeom hprojGeom
      calc
        (∑ x : Fin (n + 1) → α,
          productWeight w x * Real.exp (convexDistance x A ^ 2 / 4)) =
            ∑ c : α, w 0 c * (∑ x : Fin n → α, v x * Real.exp (X c x)) := by
          rw [sum_head_tail]
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [productWeight_cons]
          change (w 0 c * v x) * Real.exp (X c x) =
            w 0 c * (v x * Real.exp (X c x))
          ring
        _ ≤ 1 / pA := hstep

end NumStability.HDP.Probability.ConvexDistance.FiniteProduct

end
