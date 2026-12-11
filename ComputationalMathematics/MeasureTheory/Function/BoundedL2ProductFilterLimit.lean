import ComputationalMathematics.MeasureTheory.Function.BoundedL2Product
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Bounded-coefficient strong products along arbitrary filters

Density of simple functions approximates every L2 vector, in the L2 norm, by a.e. bounded
L2 vectors. With the operator bounds of the Hölder product with an a.e. bounded coefficient,
this gives strong convergence of bounded-coefficient products along arbitrary filters,
including punctured real-time difference quotients, in the original L2 norms.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NumStability.MeasureTheory.Function.BoundedL2ProductFilterLimit

open BoundedL2Product

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
  {β : Type*} (l : Filter β)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [IsProbabilityMeasure μ] in
/-- Simple functions are dense in L2, so every L2 vector is approximated in the L2 norm by
a.e. bounded L2 vectors. -/
theorem exists_bounded_L2_approximation (v : Lp ℝ 2 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Lp ℝ 2 μ, ∃ D : ℝ, 0 ≤ D ∧ (∀ᵐ p ∂μ, |w p| ≤ D) ∧ ‖v - w‖ < ε := by
  obtain ⟨w, hw⟩ := (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ)
    (p := (2 : ℝ≥0∞)) (by norm_num)).exists_dist_lt v hε
  obtain ⟨D, hD⟩ := (Lp.simpleFunc.toSimpleFunc w).exists_forall_norm_le
  refine ⟨w, max D 0, le_max_right _ _, ?_, ?_⟩
  · filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun w] with p hp
    rw [← hp, ← Real.norm_eq_abs]
    exact (hD p).trans (le_max_left _ _)
  · simpa only [dist_eq_norm] using hw

/-- Uniformly bounded coefficients converging along any filter act strongly
on EVERY actual L2 vector, without a pointwise bound on that vector. -/
theorem coefficientProduct_tendsto_fixed (C : ℝ) (hC : 0 ≤ C)
    (u : β → Lp ℝ 2 μ) (u' v : Lp ℝ 2 μ)
    (hu : ∀ n, ∀ᵐ p ∂μ, |u n p| ≤ C) (hu' : ∀ᵐ p ∂μ, |u' p| ≤ C)
    (hlimu : Tendsto u l (𝓝 u')) :
    Tendsto (fun n => coefficientProduct μ C (u n) (hu n) v) l
      (𝓝 (coefficientProduct μ C u' hu' v)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hCp : 0 < C + 1 := by linarith
  obtain ⟨w, D, hD, hwD, hw⟩ := exists_bounded_L2_approximation μ v
    (ε / (4 * (C + 1))) (by positivity)
  have hmiddle := BoundedL2Product.coefficientProduct_tendsto μ C D hC hD u (fun _ => w) u' w
    hu hu' hwD hlimu tendsto_const_nhds
  filter_upwards [Metric.tendsto_nhds.1 hmiddle (ε / 2) (by positivity)] with n hn
  have herr : 2 * C * ‖v - w‖ < ε / 2 := by
    calc
      2 * C * ‖v - w‖ ≤ 2 * (C + 1) * ‖v - w‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < 2 * (C + 1) * (ε / (4 * (C + 1))) :=
        mul_lt_mul_of_pos_left hw (by positivity)
      _ = ε / 2 := by field_simp; ring
  have hmid : ‖coefficientProduct μ C (u n) (hu n) w -
      coefficientProduct μ C u' hu' w‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hn
  rw [dist_eq_norm]
  have hsplit := (norm_sub_le_norm_sub_add_norm_sub
    (coefficientProduct μ C (u n) (hu n) v)
    (coefficientProduct μ C (u n) (hu n) w)
    (coefficientProduct μ C u' hu' v)).trans
    (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub
      (coefficientProduct μ C (u n) (hu n) w)
      (coefficientProduct μ C u' hu' w)
      (coefficientProduct μ C u' hu' v)))
  have hleft := coefficientProduct_sub_norm_le μ C hC (u n) v w (hu n)
  have hright := coefficientProduct_sub_norm_le μ C hC u' w v hu'
  rw [norm_sub_rev w v] at hright
  linarith

/-- Genuine strong convergence of uniformly bounded coefficients and
arbitrary L2 factors gives strong products along EVERY filter. -/
theorem coefficientProduct_tendsto (C : ℝ) (hC : 0 ≤ C)
    (u v : β → Lp ℝ 2 μ) (u' v' : Lp ℝ 2 μ)
    (hu : ∀ n, ∀ᵐ p ∂μ, |u n p| ≤ C) (hu' : ∀ᵐ p ∂μ, |u' p| ≤ C)
    (hlimu : Tendsto u l (𝓝 u')) (hlimv : Tendsto v l (𝓝 v')) :
    Tendsto (fun n => coefficientProduct μ C (u n) (hu n) (v n)) l
      (𝓝 (coefficientProduct μ C u' hu' v')) := by
  have hf := coefficientProduct_tendsto_fixed μ l C hC u u' v' hu hu' hlimu
  have hv : Tendsto (fun n => ‖v n - v'‖) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hlimv.sub_const v').norm
  have he : Tendsto (fun n => coefficientProduct μ C (u n) (hu n) (v n) -
      coefficientProduct μ C (u n) (hu n) v') l (𝓝 0) := by
    apply squeeze_zero_norm (fun n => coefficientProduct_sub_norm_le μ C hC
      (u n) (v n) v' (hu n))
    simpa only [mul_zero] using hv.const_mul C
  simpa only [sub_add_cancel, zero_add] using he.add hf

end NumStability.MeasureTheory.Function.BoundedL2ProductFilterLimit
