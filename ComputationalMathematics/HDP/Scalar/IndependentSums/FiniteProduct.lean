import ComputationalMathematics.HDP.Scalar.IndependentSums.Hoeffding.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Bounded differences on finite product probability spaces

Pointwise coordinate oscillation bounds imply a centered sub-Gaussian MGF
under the canonical product of arbitrary probability measures on finite factors.
Measurable singletons ensure that every function on these factors is measurable.
The variance proxy `∑ i, c i ^ 2` is deliberately nonoptimal: the MGF bound is
`exp ((∑ i, c i ^ 2) * t ^ 2 / 2)`. Zero energy and tail bounds are included.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NumStability.HDP.Scalar.IndependentSums.FiniteProduct

universe u v

/-- Pointwise coordinate oscillation; zero-mass atoms are allowed. -/
def CoordinateOscillation {n : ℕ} {α : Fin n → Type u}
    (f : ((i : Fin n) → α i) → ℝ) (c : Fin n → ℝ≥0) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i

private lemma width_proxy (c : ℝ≥0) :
    ‖(c : ℝ) - -(c : ℝ)‖₊ / 2 = c := by
  apply NNReal.eq
  simp only [NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat]
  have hc : 0 ≤ (c : ℝ) - -(c : ℝ) := by linarith [c.coe_nonneg]
  rw [Real.norm_eq_abs, abs_of_nonneg hc]
  ring

/-- Averaging a slice moves its value by at most its diameter. -/
private lemma centered_slice_abs_le
    {A : Type u} {B : Type v} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ]
    (F : A × B → ℝ) (c : ℝ≥0)
    (hdiam : ∀ b a a', |F (a, b) - F (a', b)| ≤ c)
    (a : A) (b : B) :
    |F (a, b) - ∫ a', F (a', b) ∂μ| ≤ c := by
  have hid : F (a, b) - ∫ a', F (a', b) ∂μ =
      ∫ a', F (a, b) - F (a', b) ∂μ := by
    rw [integral_sub (integrable_const _) Integrable.of_finite]
    simp
  rw [hid, ← Real.norm_eq_abs]
  have hbound : ∀ᵐ a' ∂μ, ‖F (a, b) - F (a', b)‖ ≤ (c : ℝ) :=
    Filter.Eventually.of_forall fun a' => by
      simpa only [Real.norm_eq_abs] using hdiam b a a'
  simpa using norm_integral_le_of_norm_le_const hbound

/-- The sole probabilistic induction step. The second MGF hypothesis is the
induction hypothesis for the averaged function, not a final-theorem premise. -/
private lemma pair_step
    {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : A × B → ℝ) (c v : ℝ≥0)
    (hdiam : ∀ b a a', |F (a, b) - F (a', b)| ≤ c)
    (hg : HasSubgaussianMGF
      (fun b => (∫ a, F (a, b) ∂μ) - ∫ b', ∫ a, F (a, b') ∂μ ∂ν) v ν) :
    HasSubgaussianMGF
      (fun z => F z - ∫ z', F z' ∂μ.prod ν) (c ^ 2 + v) (μ.prod ν) := by
  let g : B → ℝ := fun b => ∫ a, F (a, b) ∂μ
  let m : ℝ := ∫ b, g b ∂ν
  let M : ℝ := ∫ z, F z ∂μ.prod ν
  have hmean : M = m := integral_prod_symm F Integrable.of_finite
  have hslice (b : B) :
      HasSubgaussianMGF (fun a => F (a, b) - g b) (c ^ 2) μ := by
    have hbound : ∀ᵐ a ∂μ,
        F (a, b) - g b ∈ Set.Icc (-(c : ℝ)) (c : ℝ) :=
      Filter.Eventually.of_forall fun a =>
        abs_le.mp (centered_slice_abs_le μ F c hdiam a b)
    have hm : ∫ a, F (a, b) - g b ∂μ = 0 := by
      rw [integral_sub Integrable.of_finite (integrable_const _)]
      simp [g]
    have h := NumStability.HDP.Scalar.IndependentSums.Hoeffding.hoeffdingBoundedMGF
      (μ := μ) (X := fun a => F (a, b) - g b)
      (a := -(c : ℝ)) (b := (c : ℝ))
      (measurable_of_finite _).aemeasurable hbound hm
    simpa only [width_proxy] using h
  refine ⟨fun _ => Integrable.of_finite, ?_⟩
  intro t
  have hfactor (b : B) :
      (∫ a, Real.exp (t * (F (a, b) - M)) ∂μ) =
        Real.exp (t * (g b - m)) *
          ∫ a, Real.exp (t * (F (a, b) - g b)) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    rw [← Real.exp_add]
    congr 1
    rw [hmean]
    ring
  change (∫ z, Real.exp (t * (F z - M)) ∂μ.prod ν) ≤ _
  calc
    (∫ z, Real.exp (t * (F z - M)) ∂μ.prod ν)
        = ∫ b, ∫ a, Real.exp (t * (F (a, b) - M)) ∂μ ∂ν :=
      integral_prod_symm _ Integrable.of_finite
    _ = ∫ b, Real.exp (t * (g b - m)) *
        (∫ a, Real.exp (t * (F (a, b) - g b)) ∂μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards with b
      exact hfactor b
    _ ≤ ∫ b, Real.exp (t * (g b - m)) *
        Real.exp (((c ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) ∂ν := by
      apply integral_mono_ae Integrable.of_finite Integrable.of_finite
      filter_upwards with b
      exact mul_le_mul_of_nonneg_left ((hslice b).mgf_le t)
        (le_of_lt (Real.exp_pos _))
    _ = (∫ b, Real.exp (t * (g b - m)) ∂ν) *
        Real.exp (((c ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
      rw [integral_mul_const]
    _ ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) *
        Real.exp (((c ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
      exact mul_le_mul_of_nonneg_right (hg.mgf_le t) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (((c ^ 2 + v : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring

/-- Canonical finite-product splitting. First-coordinate exposure is the
last-coordinate induction after reindexing; no coordinate law is restricted. -/
private lemma integral_pi_succ
    {n : ℕ} {α : Fin (n + 1) → Type u}
    [∀ i, MeasurableSpace (α i)]
    (μ : (i : Fin (n + 1)) → Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (H : ((i : Fin (n + 1)) → α i) → ℝ) :
    (∫ x, H x ∂Measure.pi μ) =
      ∫ z : α 0 × ((i : Fin n) → α i.succ), H (Fin.cons z.1 z.2)
        ∂(μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ)) := by
  have h := ((measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))).symm).integral_comp' H
  have heq (z : α 0 × ((i : Fin n) → α i.succ)) :
      (MeasurableEquiv.piFinSuccAbove α (0 : Fin (n + 1))).symm z = Fin.cons z.1 z.2 := by
    change (Fin.insertNthEquiv α 0) z = _
    rw [Fin.insertNthEquiv_zero]
    rfl
  simpa only [heq] using! h.symm

/-- Centered finite-product bounded differences, with loose variance proxy
`∑ cᵢ²`. Every final hypothesis is structural or a coordinate oscillation bound. -/
theorem canonical_product_subgaussian :
    ∀ (n : ℕ) (α : Fin n → Type u)
      [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
      [∀ i, MeasurableSingletonClass (α i)]
      (μ : (i : Fin n) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      (f : ((i : Fin n) → α i) → ℝ) (c : Fin n → ℝ≥0),
      CoordinateOscillation f c →
      HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi μ)
        (∑ i, c i ^ 2) (Measure.pi μ) := by
  intro n
  induction n with
  | zero =>
      intro α _ _ _ μ _ f c _
      let z : (i : Fin 0) → α i := fun i => Fin.elim0 i
      have hevery (x : (i : Fin 0) → α i) : f x = f z :=
        congrArg f (Subsingleton.elim x z)
      have hmean : (∫ x, f x ∂Measure.pi μ) = f z := by
        calc
          (∫ x, f x ∂Measure.pi μ) = ∫ _x, f z ∂Measure.pi μ :=
            integral_congr_ae (Filter.Eventually.of_forall hevery)
          _ = f z := by simp
      have hzero : (fun x => f x - ∫ y, f y ∂Measure.pi μ) = fun _ => 0 := by
        funext x
        rw [hevery x, hmean]
        ring
      simpa only [hzero, Finset.univ_eq_empty, Finset.sum_empty] using
        (HasSubgaussianMGF.fun_zero (μ := Measure.pi μ))
  | succ n ih =>
      intro α _ _ _ μ _ f c hosc
      let β : Fin n → Type u := fun i => α i.succ
      let μ' : (i : Fin n) → Measure (β i) := fun i => μ i.succ
      let ν : Measure ((i : Fin n) → β i) := Measure.pi μ'
      let F : α 0 × ((i : Fin n) → β i) → ℝ := fun z => f (Fin.cons z.1 z.2)
      let g : ((i : Fin n) → β i) → ℝ := fun y => ∫ a, F (a, y) ∂μ 0
      let c' : Fin n → ℝ≥0 := fun i => c i.succ
      have hdiam : ∀ y a a', |F (a, y) - F (a', y)| ≤ c 0 := by
        intro y a a'
        apply hosc 0 (Fin.cons a y) (Fin.cons a' y)
        intro j hj
        cases j using Fin.cases with
        | zero => exact (hj rfl).elim
        | succ j => simp
      have hgosc : CoordinateOscillation g c' := by
        intro i x y hxy
        change |(∫ a, F (a, x) ∂μ 0) - (∫ a, F (a, y) ∂μ 0)| ≤ (c i.succ : ℝ)
        rw [← integral_sub Integrable.of_finite Integrable.of_finite, ← Real.norm_eq_abs]
        have hb : ∀ᵐ a ∂μ 0, ‖F (a, x) - F (a, y)‖ ≤ (c i.succ : ℝ) := by
          filter_upwards with a
          rw [Real.norm_eq_abs]
          apply hosc i.succ (Fin.cons a x) (Fin.cons a y)
          intro j hj
          cases j using Fin.cases with
          | zero => simp
          | succ j =>
              simpa using hxy j (fun h => hj (by simp [h]))
        simpa using norm_integral_le_of_norm_le_const hb
      have hg := ih β μ' g c' hgosc
      have hpair := pair_step (μ 0) ν F (c 0) (∑ i, c' i ^ 2) hdiam hg
      have hmean : (∫ x, f x ∂Measure.pi μ) = ∫ z, F z ∂(μ 0).prod ν := by
        simpa only [F, ν, μ', β] using integral_pi_succ μ f
      refine ⟨fun _ => Integrable.of_finite, ?_⟩
      intro t
      change (∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ) ≤ _
      rw [integral_pi_succ μ (fun x => Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)))]
      rw [hmean, Fin.sum_univ_succ]
      simpa only [ProbabilityTheory.mgf, F, ν, μ', β, c'] using hpair.mgf_le t

theorem canonical_product_zero_energy
    {n : ℕ} {α : Fin n → Type u}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (μ : (i : Fin n) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ((i : Fin n) → α i) → ℝ) (c : Fin n → ℝ≥0)
    (hosc : CoordinateOscillation f c) (hz : ∑ i, c i ^ 2 = 0) :
    (fun x => f x - ∫ y, f y ∂Measure.pi μ) =ᵐ[Measure.pi μ] 0 := by
  have h := canonical_product_subgaussian n α μ f c hosc
  rw [hz] at h
  exact h.ae_eq_zero_of_hasSubgaussianMGF_zero

theorem canonical_product_upper_tail
    {n : ℕ} {α : Fin n → Type u}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (μ : (i : Fin n) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ((i : Fin n) → α i) → ℝ) (c : Fin n → ℝ≥0)
    (hosc : CoordinateOscillation f c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ i, c i ^ 2 : ℝ≥0) : ℝ))) :=
  (canonical_product_subgaussian n α μ f c hosc).measure_ge_le ht

theorem canonical_product_two_sided_tail
    {n : ℕ} {α : Fin n → Type u}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (μ : (i : Fin n) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ((i : Fin n) → α i) → ℝ) (c : Fin n → ℝ≥0)
    (hosc : CoordinateOscillation f c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((∑ i, c i ^ 2 : ℝ≥0) : ℝ))) := by
  let Z := fun x => f x - ∫ y, f y ∂Measure.pi μ
  have h := canonical_product_subgaussian n α μ f c hosc
  have hu := h.measure_ge_le ht
  have hl := h.neg.measure_ge_le ht
  have hevent : {x | t ≤ |Z x|} = {x | t ≤ Z x} ∪ {x | t ≤ -Z x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  change (Measure.pi μ).real {x | t ≤ |Z x|} ≤ _
  rw [hevent]
  calc
    _ ≤ (Measure.pi μ).real {x | t ≤ Z x} + (Measure.pi μ).real {x | t ≤ -Z x} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * ((∑ i, c i ^ 2 : ℝ≥0) : ℝ))) +
        Real.exp (-t ^ 2 / (2 * ((∑ i, c i ^ 2 : ℝ≥0) : ℝ))) :=
      add_le_add hu hl
    _ = _ := by ring

/-- Real-valued nonnegative constants: the explicit centered MGF conclusion. -/
theorem canonical_product_mgf_real
    {n : ℕ} {α : Fin n → Type u}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (μ : (i : Fin n) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ((i : Fin n) → α i) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hosc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    (t : ℝ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ) ≤
      Real.exp ((∑ i, c i ^ 2) * t ^ 2 / 2) := by
  let c' : Fin n → ℝ≥0 := fun i => ⟨c i, hc i⟩
  have h' : CoordinateOscillation f c' := hosc
  have h := (canonical_product_subgaussian n α μ f c' h').mgf_le t
  simpa [ProbabilityTheory.mgf, c'] using! h

theorem canonical_product_upper_tail_real
    {n : ℕ} {α : Fin n → Type u}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (μ : (i : Fin n) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ((i : Fin n) → α i) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hosc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, c i ^ 2)) := by
  let c' : Fin n → ℝ≥0 := fun i => ⟨c i, hc i⟩
  have h' : CoordinateOscillation f c' := hosc
  have h := canonical_product_upper_tail μ f c' h' ht
  simpa [c'] using! h

end NumStability.HDP.Scalar.IndependentSums.FiniteProduct
