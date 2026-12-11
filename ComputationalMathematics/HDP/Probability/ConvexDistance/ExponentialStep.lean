import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted exponential interpolation

Finite weighted exponential estimates, scalar interpolation and conditional bounds used in product induction.
-/

namespace NumStability.HDP.Probability.ConvexDistance.ExponentialStep

open scoped BigOperators

section

variable {ι κ : Type*}

theorem weighted_exp_shift_bound
    (s : Finset ι) (w X Y : ι → ℝ) (c M : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (hXY : ∀ j ∈ s, X j ≤ Y j + c)
    (hY : (∑ j ∈ s, w j * Real.exp (Y j)) ≤ M) :
    (∑ j ∈ s, w j * Real.exp (X j)) ≤ Real.exp c * M := by
  have hpoint : ∀ j ∈ s, Real.exp (X j) ≤ Real.exp c * Real.exp (Y j) := by
    intro j hj
    calc
      Real.exp (X j) ≤ Real.exp (Y j + c) := Real.exp_le_exp.mpr (hXY j hj)
      _ = Real.exp c * Real.exp (Y j) := by rw [Real.exp_add]; ring
  calc
    (∑ j ∈ s, w j * Real.exp (X j)) ≤
        ∑ j ∈ s, w j * (Real.exp c * Real.exp (Y j)) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hpoint j hj) (hw j hj)
    _ = Real.exp c * (∑ j ∈ s, w j * Real.exp (Y j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ Real.exp c * M := mul_le_mul_of_nonneg_left hY (Real.exp_pos c).le

theorem weighted_exp_log_mixture
    (s : Finset ι) (w A B : ι → ℝ) (r p a : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (hr : 0 < r) (hp : 0 < p) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hA : (∑ j ∈ s, w j * Real.exp (A j)) ≤ 1 / r)
    (hB : (∑ j ∈ s, w j * Real.exp (B j)) ≤ 1 / p) :
    (∑ j ∈ s, w j * Real.exp
      (a * (Real.log r + A j) + (1 - a) * (Real.log p + B j))) ≤ 1 := by
  have hpoint : ∀ j ∈ s,
      Real.exp (a * (Real.log r + A j) + (1 - a) * (Real.log p + B j)) ≤
        (a * r) * Real.exp (A j) + ((1 - a) * p) * Real.exp (B j) := by
    intro j hj
    have h := convexOn_exp.2
      (Set.mem_univ (Real.log r + A j)) (Set.mem_univ (Real.log p + B j))
      ha0 (sub_nonneg.mpr ha1) (show a + (1 - a) = 1 by ring)
    simpa only [smul_eq_mul, Real.exp_add, Real.exp_log hr, Real.exp_log hp,
      mul_assoc] using h
  calc
    (∑ j ∈ s, w j * Real.exp
      (a * (Real.log r + A j) + (1 - a) * (Real.log p + B j))) ≤
        ∑ j ∈ s, w j * ((a * r) * Real.exp (A j) +
          ((1 - a) * p) * Real.exp (B j)) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hpoint j hj) (hw j hj)
    _ = (a * r) * (∑ j ∈ s, w j * Real.exp (A j)) +
          ((1 - a) * p) * (∑ j ∈ s, w j * Real.exp (B j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ (a * r) * (1 / r) + ((1 - a) * p) * (1 / p) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hA (mul_nonneg ha0 hr.le))
        (mul_le_mul_of_nonneg_left hB (mul_nonneg (sub_nonneg.mpr ha1) hp.le))
    _ = 1 := by
      simp only [one_div, mul_assoc, mul_inv_cancel₀ hr.ne', mul_inv_cancel₀ hp.ne',
        mul_one]
      ring

private theorem exp_one_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have hsmall := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  have hrel : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by rw [hrel]; linarith
  calc
    Real.exp (1 / 4 : ℝ) ≤ Real.exp (Real.log (4 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr hlog
    _ = 4 / 3 := Real.exp_log (by norm_num)
    _ ≤ 2 := by norm_num

/-- A single conditional expectation. No positive-fiber premise is used at `r=0`. -/
theorem conditional_bound
    (scalarOptimizer : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        Real.exp ((1 - a) ^ 2 / 4 - a * Real.log q) ≤ 2 - q)
    (s : Finset ι) (w X A B : ι → ℝ) (r pB : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (hr0 : 0 ≤ r) (hrB : r ≤ pB) (hpB : 0 < pB)
    (hA : 0 < r → (∑ j ∈ s, w j * Real.exp (A j)) ≤ 1 / r)
    (hB : (∑ j ∈ s, w j * Real.exp (B j)) ≤ 1 / pB)
    (hgeom : 0 < r → ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ j ∈ s,
      X j ≤ a * A j + (1 - a) * B j + (1 - a) ^ 2 / 4)
    (hprojGeom : ∀ j ∈ s, X j ≤ B j + 1 / 4) :
    (∑ j ∈ s, w j * Real.exp (X j)) ≤ (2 - r / pB) / pB := by
  by_cases hr : 0 < r
  · obtain ⟨a, ha0, ha1, hopt⟩ := scalarOptimizer (r / pB)
      (div_nonneg hr.le hpB.le) ((div_le_iff₀ hpB).2 (by simpa using hrB))
    let L : ι → ℝ := fun j =>
      a * (Real.log r + A j) + (1 - a) * (Real.log pB + B j)
    let c : ℝ := (1 - a) ^ 2 / 4 - a * Real.log r - (1 - a) * Real.log pB
    have hmix : (∑ j ∈ s, w j * Real.exp (L j)) ≤ 1 :=
      weighted_exp_log_mixture s w A B r pB a hw hr hpB ha0 ha1 (hA hr) hB
    have hXL : ∀ j ∈ s, X j ≤ L j + c := by
      intro j hj
      dsimp [L, c]
      nlinarith [hgeom hr a ha0 ha1 j hj]
    have hshift := weighted_exp_shift_bound s w X L c 1 hw hXL hmix
    have hc : c = ((1 - a) ^ 2 / 4 - a * Real.log (r / pB)) - Real.log pB := by
      dsimp [c]
      rw [Real.log_div hr.ne' hpB.ne']
      ring
    calc
      (∑ j ∈ s, w j * Real.exp (X j)) ≤ Real.exp c := by
        simpa only [mul_one] using hshift
      _ = Real.exp ((1 - a) ^ 2 / 4 - a * Real.log (r / pB)) / pB := by
        rw [hc, Real.exp_sub, Real.exp_log hpB]
      _ ≤ (2 - r / pB) / pB := div_le_div_of_nonneg_right hopt hpB.le
  · have hrzero : r = 0 := by linarith
    have hshift := weighted_exp_shift_bound s w X B (1 / 4) (1 / pB) hw hprojGeom hB
    calc
      (∑ j ∈ s, w j * Real.exp (X j)) ≤ Real.exp (1 / 4 : ℝ) * (1 / pB) := hshift
      _ = Real.exp (1 / 4 : ℝ) / pB := by ring
      _ ≤ 2 / pB := div_le_div_of_nonneg_right exp_one_quarter_le_two hpB.le
      _ = (2 - r / pB) / pB := by rw [hrzero]; simp

theorem mass_ratio_bounds
    (t : Finset κ) (μ r : κ → ℝ) (pA pB : ℝ)
    (hμ : ∀ i ∈ t, 0 ≤ μ i) (hμ1 : (∑ i ∈ t, μ i) = 1)
    (hrB : ∀ i ∈ t, r i ≤ pB) (hpA : 0 < pA) (hpB : 0 < pB)
    (hmass : (∑ i ∈ t, μ i * r i) = pA) :
    0 < pA / pB ∧ pA / pB ≤ 1 := by
  refine ⟨div_pos hpA hpB, (div_le_iff₀ hpB).2 ?_⟩
  simp only [one_mul]
  calc
    pA = ∑ i ∈ t, μ i * r i := hmass.symm
    _ ≤ ∑ i ∈ t, μ i * pB :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrB i hi) (hμ i hi)
    _ = pB := by rw [← Finset.sum_mul, hμ1, one_mul]

theorem average_conditional_bounds
    (t : Finset κ) (μ r E : κ → ℝ) (pA pB : ℝ)
    (hμ : ∀ i ∈ t, 0 ≤ μ i) (hμ1 : (∑ i ∈ t, μ i) = 1)
    (hpA : 0 < pA) (hpB : 0 < pB)
    (hmass : (∑ i ∈ t, μ i * r i) = pA)
    (hconditional : ∀ i ∈ t, E i ≤ (2 - r i / pB) / pB) :
    (∑ i ∈ t, μ i * E i) ≤ 1 / pA := by
  have hsumr : (∑ i ∈ t, μ i * (r i / pB)) = pA / pB := by
    calc
      (∑ i ∈ t, μ i * (r i / pB)) = (∑ i ∈ t, μ i * r i) / pB := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = pA / pB := by rw [hmass]
  have hsumtwo : (∑ i ∈ t, μ i * 2) = 2 := by rw [← Finset.sum_mul, hμ1]; ring
  have havg : (∑ i ∈ t, μ i * E i) ≤ (2 - pA / pB) / pB := by
    calc
      (∑ i ∈ t, μ i * E i) ≤ ∑ i ∈ t, μ i * ((2 - r i / pB) / pB) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hconditional i hi) (hμ i hi)
      _ = (∑ i ∈ t, μ i * (2 - r i / pB)) / pB := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ((∑ i ∈ t, μ i * 2) - ∑ i ∈ t, μ i * (r i / pB)) / pB := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (2 - pA / pB) / pB := by rw [hsumtwo, hsumr]
  let q : ℝ := pA / pB
  have hq : q * (2 - q) ≤ 1 := by nlinarith [sq_nonneg (q - 1)]
  have hmassq : pA = q * pB := by dsimp [q]; field_simp [hpB.ne']
  have hfinal : (2 - pA / pB) / pB ≤ 1 / pA := by
    apply (div_le_iff₀ hpB).2
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ hpA).2
    change (2 - q) * pA ≤ pB
    rw [hmassq]
    nlinarith [mul_le_mul_of_nonneg_right hq hpB.le]
  exact havg.trans hfinal

/-- The finite sum step ready for genuine lower-dimensional moment hypotheses. -/
theorem finite_product_one_step
    (scalarOptimizer : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        Real.exp ((1 - a) ^ 2 / 4 - a * Real.log q) ≤ 2 - q)
    (s : Finset ι) (t : Finset κ) (w : ι → ℝ) (μ r : κ → ℝ)
    (X A : κ → ι → ℝ) (B : ι → ℝ) (pA pB : ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (hμ : ∀ i ∈ t, 0 ≤ μ i) (hμ1 : (∑ i ∈ t, μ i) = 1)
    (hr0 : ∀ i ∈ t, 0 ≤ r i) (hrB : ∀ i ∈ t, r i ≤ pB)
    (hpA : 0 < pA) (hpB : 0 < pB)
    (hmass : (∑ i ∈ t, μ i * r i) = pA)
    (hA : ∀ i ∈ t, 0 < r i → (∑ j ∈ s, w j * Real.exp (A i j)) ≤ 1 / r i)
    (hB : (∑ j ∈ s, w j * Real.exp (B j)) ≤ 1 / pB)
    (hgeom : ∀ i ∈ t, 0 < r i → ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ j ∈ s,
      X i j ≤ a * A i j + (1 - a) * B j + (1 - a) ^ 2 / 4)
    (hprojGeom : ∀ i ∈ t, ∀ j ∈ s, X i j ≤ B j + 1 / 4) :
    (∑ i ∈ t, μ i * (∑ j ∈ s, w j * Real.exp (X i j))) ≤ 1 / pA := by
  apply average_conditional_bounds t μ r
    (fun i => ∑ j ∈ s, w j * Real.exp (X i j)) pA pB hμ hμ1 hpA hpB hmass
  intro i hi
  exact conditional_bound scalarOptimizer s w (X i) (A i) B (r i) pB hw
    (hr0 i hi) (hrB i hi) hpB (hA i hi) hB (hgeom i hi) (hprojGeom i hi)

end

end NumStability.HDP.Probability.ConvexDistance.ExponentialStep
