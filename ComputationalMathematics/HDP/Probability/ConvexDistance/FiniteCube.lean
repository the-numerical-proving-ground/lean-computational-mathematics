import ComputationalMathematics.HDP.Probability.ConvexDistance.EuclideanSublevels
import ComputationalMathematics.HDP.Probability.ConvexDistance.FiniteProduct
import ComputationalMathematics.HDP.Probability.ConvexDistance.Geometry
import ComputationalMathematics.HDP.Probability.ConvexDistance.ProductWeights
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Median tails on finite coordinate products

Weighted Markov estimates and finite-product convex distance yield two one-sided tails for convex Lipschitz observables on an intrinsic domain.
-/

noncomputable section

namespace NumStability.HDP.Probability.ConvexDistance.FiniteCube

open scoped BigOperators NNReal
open NumStability.HDP.Probability.ConvexDistance.Geometry NumStability.HDP.Probability.ConvexDistance.ProductWeights

section WeightedMarkov

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [DecidableEq Ω] in
theorem weighted_exp_set_bound
    (w E : Ω → ℝ) (C : Finset Ω) (K M : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hC : ∀ x ∈ C, K ≤ E x)
    (hmoment : (∑ x, w x * Real.exp (E x)) ≤ M) :
    mass w C * Real.exp K ≤ M := by
  calc
    mass w C * Real.exp K = ∑ x ∈ C, w x * Real.exp K := by
      rw [mass, Finset.sum_mul]
    _ ≤ ∑ x ∈ C, w x * Real.exp (E x) :=
      Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hC x hx)) (hw x)
    _ ≤ ∑ x, w x * Real.exp (E x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun x hx hnot => mul_nonneg (hw x) (Real.exp_pos _).le)
    _ ≤ M := hmoment

end WeightedMarkov

theorem energy_threshold_of_gap {L t d : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hd : 0 ≤ d) (hgap : t ≤ 2 * L * d) :
    t ^ 2 / (16 * L ^ 2) ≤ d ^ 2 / 4 := by
  have hplus : 0 ≤ 2 * L * d + t := by positivity
  have hproduct := mul_nonneg (sub_nonneg.mpr hgap) hplus
  apply (div_le_iff₀ (show 0 < 16 * L ^ 2 by positivity)).2
  nlinarith

theorem bound_of_mass_exp_le_two {p K : ℝ} (h : p * Real.exp K ≤ 2) :
    p ≤ 2 * Real.exp (-K) := by
  have hdiv : p ≤ 2 / Real.exp K := (le_div_iff₀ (Real.exp_pos K)).2 h
  simpa only [Real.exp_neg, div_eq_mul_inv] using hdiv

section FiniteAlphabet

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The real tuple obtained by applying `e` to each coordinate of `x`. -/
def realTuple {n : ℕ} (e : α → ℝ) (x : Fin n → α) : Fin n → ℝ :=
  fun i => e (x i)

/-- The value of `f` at the point of `ℝⁿ` obtained by applying `e` to each coordinate of `x`. -/
def observable {n : ℕ} (e : α → ℝ) (f : E n → ℝ) (x : Fin n → α) : ℝ :=
  f (point (realTuple e x))

/-- The set of points `x` with `F x ≤ s`. -/
def sublevel {n : ℕ} (F : (Fin n → α) → ℝ) (s : ℝ) : Finset (Fin n → α) :=
  Finset.univ.filter (fun x => F x ≤ s)

/-- The set of points `x` with `s ≤ F x`. -/
def superlevel {n : ℕ} (F : (Fin n → α) → ℝ) (s : ℝ) : Finset (Fin n → α) :=
  Finset.univ.filter (fun x => s ≤ F x)

omit [Fintype α] in
theorem mismatch_realTuple {n : ℕ} {e : α → ℝ} (he : Function.Injective e)
    (x a : Fin n → α) :
    mismatch (realTuple e x) (realTuple e a) = mismatch x a := by
  ext i
  change (if e (x i) = e (a i) then (0 : ℝ) else 1) =
    (if x i = a i then (0 : ℝ) else 1)
  simp only [he.eq_iff]

omit [Fintype α] in
theorem convexDistance_realTuple {n : ℕ} {e : α → ℝ} (he : Function.Injective e)
    (x : Fin n → α) (A : Finset (Fin n → α)) :
    convexDistance (realTuple e x) (A.image (realTuple e)) = convexDistance x A := by
  have hvertices : mismatch (realTuple e x) ''
      (↑(A.image (realTuple e)) : Set (Fin n → ℝ)) =
        mismatch x '' (↑A : Set (Fin n → α)) := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨a, ha, (mismatch_realTuple he x a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨realTuple e a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        mismatch_realTuple he x a⟩
  unfold convexDistance mismatchHull
  rw [hvertices]

omit [Fintype α] in
theorem alphabet_sublevel_separation {n : ℕ}
    (e : α → ℝ) (he : Function.Injective e) (heBound : ∀ a, |e a| ≤ 1)
    {D : Set (E n)} {f : E n → ℝ} {L : ℝ≥0}
    (hf : ConvexOn ℝ D f) (hLip : LipschitzOnWith L f D)
    (hDomain : ∀ x : Fin n → α, point (realTuple e x) ∈ D)
    (x : Fin n → α) (A : Finset (Fin n → α)) (s : ℝ)
    (hAne : A.Nonempty) (hsub : ∀ a ∈ A, observable e f a ≤ s) :
    observable e f x - s ≤ 2 * (L : ℝ) * convexDistance x A := by
  have hAD : ∀ a ∈ A.image (realTuple e), point a ∈ D := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hDomain b
  have hAbound : ∀ a ∈ A.image (realTuple e), ∀ i, |a i| ≤ 1 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    intro i
    exact heBound (b i)
  have hsubReal : ∀ a ∈ A.image (realTuple e), f (point a) ≤ s := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hsub b hb
  have h := convex_lipschitz_sublevel_le_convexDistance hf hLip
    (hDomain x) hAD (fun i => heBound (x i)) hAbound
    (hAne.image (realTuple e)) hsubReal
  rw [convexDistance_realTuple he x A] at h
  exact h


theorem finite_cube_median_tails {n : ℕ}
    (w : Fin n → α → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hw1 : ∀ i, (∑ a, w i a) = 1)
    (e : α → ℝ) (he : Function.Injective e) (heBound : ∀ a, |e a| ≤ 1)
    {D : Set (E n)} {f : E n → ℝ} {L : ℝ≥0}
    (hf : ConvexOn ℝ D f) (hLip : LipschitzOnWith L f D)
    (hDomain : ∀ x : Fin n → α, point (realTuple e x) ∈ D)
    (hL : 0 < (L : ℝ)) (m t : ℝ) (ht : 0 < t)
    (hmedLow : (1 / 2 : ℝ) ≤
      mass (productWeight w) (sublevel (observable e f) m))
    (hmedHigh : (1 / 2 : ℝ) ≤
      mass (productWeight w) (superlevel (observable e f) m)) :
    mass (productWeight w) (superlevel (observable e f) (m + t)) ≤
        2 * Real.exp (-(t ^ 2 / (16 * (L : ℝ) ^ 2))) ∧
      mass (productWeight w) (sublevel (observable e f) (m - t)) ≤
        2 * Real.exp (-(t ^ 2 / (16 * (L : ℝ) ^ 2))) := by
  let ρ : (Fin n → α) → ℝ := productWeight w
  let F : (Fin n → α) → ℝ := observable e f
  let K : ℝ := t ^ 2 / (16 * (L : ℝ) ^ 2)
  have hρ : ∀ x, 0 ≤ ρ x := productWeight_nonneg hw
  have hmoment : ∀ A : Finset (Fin n → α), 0 < mass ρ A →
      (∑ x : Fin n → α, ρ x * Real.exp (convexDistance x A ^ 2 / 4)) ≤
        1 / mass ρ A :=
    fun A hA => NumStability.HDP.Probability.ConvexDistance.FiniteProduct.finite_product_convexDistance_moment
      n w hw hw1 A hA
  have hsep : ∀ A : Finset (Fin n → α), A.Nonempty → ∀ s : ℝ,
      (∀ a ∈ A, F a ≤ s) → ∀ x : Fin n → α,
        F x - s ≤ 2 * (L : ℝ) * convexDistance x A := by
    intro A hA s hsub x
    exact alphabet_sublevel_separation e he heBound hf hLip hDomain x A s hA hsub
  constructor
  · let A : Finset (Fin n → α) := sublevel F m
    let C : Finset (Fin n → α) := superlevel F (m + t)
    have hpA : 0 < mass ρ A := by
      have h := hmedLow
      change (1 / 2 : ℝ) ≤ mass ρ A at h
      linarith
    have hsub : ∀ a ∈ A, F a ≤ m := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    have henergy : ∀ x ∈ C, K ≤ convexDistance x A ^ 2 / 4 := by
      intro x hx
      have hxF : m + t ≤ F x := (Finset.mem_filter.mp hx).2
      have hgap := hsep A (nonempty_of_mass_pos hpA) m hsub x
      apply energy_threshold_of_gap hL ht Metric.infDist_nonneg
      change t ≤ 2 * (L : ℝ) * convexDistance x A
      linarith
    have hmarkov := weighted_exp_set_bound ρ
      (fun x => convexDistance x A ^ 2 / 4) C K (1 / mass ρ A)
      hρ henergy (hmoment A hpA)
    have hinv : 1 / mass ρ A ≤ 2 := by
      apply (div_le_iff₀ hpA).2
      have h := hmedLow
      change (1 / 2 : ℝ) ≤ mass ρ A at h
      linarith
    exact bound_of_mass_exp_le_two (hmarkov.trans hinv)
  · let A : Finset (Fin n → α) := sublevel F (m - t)
    let C : Finset (Fin n → α) := superlevel F m
    by_cases hpA : 0 < mass ρ A
    · have hsub : ∀ a ∈ A, F a ≤ m - t := by
        intro a ha
        exact (Finset.mem_filter.mp ha).2
      have henergy : ∀ x ∈ C, K ≤ convexDistance x A ^ 2 / 4 := by
        intro x hx
        have hxF : m ≤ F x := (Finset.mem_filter.mp hx).2
        have hgap := hsep A (nonempty_of_mass_pos hpA) (m - t) hsub x
        apply energy_threshold_of_gap hL ht Metric.infDist_nonneg
        change t ≤ 2 * (L : ℝ) * convexDistance x A
        linarith
      have hmarkov := weighted_exp_set_bound ρ
        (fun x => convexDistance x A ^ 2 / 4) C K (1 / mass ρ A)
        hρ henergy (hmoment A hpA)
      have hhalf : (1 / 2 : ℝ) * Real.exp K ≤ mass ρ C * Real.exp K :=
        mul_le_mul_of_nonneg_right hmedHigh (Real.exp_pos K).le
      have hmul := mul_le_mul_of_nonneg_right (hhalf.trans hmarkov) hpA.le
      have hcancel : (1 / mass ρ A) * mass ρ A = 1 := by field_simp [hpA.ne']
      rw [hcancel] at hmul
      have hmassExp : mass ρ A * Real.exp K ≤ 2 := by nlinarith
      exact bound_of_mass_exp_le_two hmassExp
    · have hz : mass ρ A = 0 :=
        le_antisymm (le_of_not_gt hpA) (mass_nonneg hρ A)
      change mass ρ A ≤ 2 * Real.exp (-K)
      rw [hz]
      positivity

end FiniteAlphabet

end NumStability.HDP.Probability.ConvexDistance.FiniteCube

end
