import ComputationalMathematics.Analysis.Convex.PrekopaLeindler.OneDimensional
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Gaussian-dominated finite-dimensional integral comparison

Positive continuous Gaussian-dominated densities remain in the same class under
coordinate integration. Fubini and the one-dimensional transport proof give
the midpoint Prekopa-Leindler inequality in every finite dimension.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
namespace NumStability.PrekopaLeindler.GaussianDominated

/-- An unnormalized strictly positive continuous density with an explicit Gaussian upper envelope. -/
structure PositiveGaussianDensity (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop where
  continuous : Continuous f
  positive : ∀ x, 0 < f x
  envelope : ∃ A : ℝ, 0 < A ∧ ∃ b : ℝ, 0 < b ∧
    ∀ x, f x ≤ A * Real.exp (-b * ∑ i, (x i) ^ 2)

/-- Every positive finite-coordinate Gaussian kernel is integrable, including the empty product. -/
lemma integrable_product_kernel (n : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : Fin n → ℝ => Real.exp (-b * ∑ i, (x i) ^ 2)) volume := by
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-b * (x i) ^ 2)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (v : ℝ) => Real.exp (-b * v ^ 2))
      (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hb)
  convert hp using 1
  funext x
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]

/-- A positive Gaussian-dominated density is integrable. -/
lemma PositiveGaussianDensity.integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : PositiveGaussianDensity n f) : Integrable f volume := by
  obtain ⟨A, _, b, hb, hbound⟩ := hf.envelope
  apply ((integrable_product_kernel n b hb).const_mul A).mono' hf.continuous.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (hf.positive x)]
  exact hbound x

private lemma square_sum_cons {n : ℕ} (t : ℝ) (z : Fin n → ℝ) :
    (∑ i : Fin (n + 1), (Fin.cons t z i) ^ 2) = t ^ 2 + ∑ i, (z i) ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp

private lemma continuous_cons {n : ℕ} : Continuous (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using continuous_fst
  · simpa using! (continuous_apply j).comp continuous_snd

/-- Every one-coordinate section of a positive Gaussian-dominated density is integrable. -/
lemma PositiveGaussianDensity.integrable_section {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : PositiveGaussianDensity (n + 1) f) (z : Fin n → ℝ) :
    Integrable (fun t : ℝ => f (Fin.cons t z)) volume := by
  obtain ⟨A, hA, b, hb, hbound⟩ := hf.envelope
  have hc : Continuous (fun t : ℝ => f (Fin.cons t z)) :=
    hf.continuous.comp (continuous_cons.comp (continuous_id.prodMk continuous_const))
  apply ((integrable_exp_neg_mul_sq hb).const_mul A).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_pos (hf.positive _)]
  apply (hbound _).trans
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Real.exp_le_exp.mpr
  rw [square_sum_cons]
  have hs : 0 ≤ ∑ i : Fin n, (z i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith

/-- Integrate the first real coordinate. -/
def marginal {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∫ t : ℝ, f (Fin.cons t z)

/-- A product Gaussian envelope gives a uniform integrable bound on coordinate sections. -/
lemma section_bound {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ} {A b : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hbound : ∀ x, f x ≤ A * Real.exp (-b * ∑ i, (x i) ^ 2))
    (t : ℝ) (z : Fin n → ℝ) : f (Fin.cons t z) ≤ A * Real.exp (-b * t ^ 2) := by
  apply (hbound _).trans
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  rw [square_sum_cons]
  have hs : 0 ≤ ∑ i : Fin n, (z i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith

/-- Gaussian domination makes the coordinate marginal continuous. -/
lemma PositiveGaussianDensity.continuous_marginal {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : PositiveGaussianDensity (n + 1) f) :
    Continuous (marginal f) := by
  obtain ⟨A, hA, b, hb, hbound⟩ := hf.envelope
  apply continuous_of_dominated
    (bound := fun t : ℝ => A * Real.exp (-b * t ^ 2))
  · intro z
    exact (hf.integrable_section z).aestronglyMeasurable
  · intro z
    filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_pos (hf.positive _)]
    exact section_bound hA.le hb.le hbound t z
  · exact (integrable_exp_neg_mul_sq hb).const_mul A
  · filter_upwards [] with t
    exact hf.continuous.comp (continuous_cons.comp (continuous_const.prodMk continuous_id))

/-- A coordinate marginal of a strictly positive density is strictly positive. -/
lemma PositiveGaussianDensity.positive_marginal {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : PositiveGaussianDensity (n + 1) f) (z : Fin n → ℝ) :
    0 < marginal f z := by
  apply (integral_pos_iff_support_of_nonneg (fun t => (hf.positive _).le)
    (hf.integrable_section z)).mpr
  have hs : Function.support (fun t : ℝ => f (Fin.cons t z)) = univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (hf.positive _).ne'
  rw [hs]
  simp

/-- Positive continuous Gaussian-dominated densities are closed under coordinate integration. -/
lemma PositiveGaussianDensity.marginal {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : PositiveGaussianDensity (n + 1) f) :
    PositiveGaussianDensity n (marginal f) := by
  refine ⟨hf.continuous_marginal, hf.positive_marginal, ?_⟩
  obtain ⟨A, hA, b, hb, hbound⟩ := hf.envelope
  let I := ∫ t : ℝ, Real.exp (-b * t ^ 2)
  have hI : 0 < I := integral_exp_pos (integrable_exp_neg_mul_sq hb)
  refine ⟨A * I, mul_pos hA hI, b, hb, ?_⟩
  intro z
  have hdom (t : ℝ) : f (Fin.cons t z) ≤
      (A * Real.exp (-b * ∑ i : Fin n, (z i) ^ 2)) * Real.exp (-b * t ^ 2) := by
    apply (hbound _).trans_eq
    rw [square_sum_cons, mul_add, Real.exp_add]
    ring
  have hint := (integrable_exp_neg_mul_sq hb).const_mul
    (A * Real.exp (-b * ∑ i : Fin n, (z i) ^ 2))
  have hi := integral_mono (hf.integrable_section z) hint hdom
  rw [integral_const_mul] at hi
  dsimp [GaussianDominated.marginal, I]
  convert hi using 1
  ring

/-- Fubini identifies the total integral with the integral of the coordinate marginal. -/
lemma integral_eq_integral_marginal {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f volume) : (∫ x, f x) = ∫ z, marginal f z := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hmap : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm :
      (ℝ × (Fin n → ℝ)) → (Fin (n + 1) → ℝ)) =
      (fun p => Fin.cons p.1 p.2) := by
    funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]
  have hi := he.integrable_comp_of_integrable hf
  rw [hmap] at hi
  calc
    _ = ∫ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2) := by
      have h := he.integral_comp' f
      rw [hmap] at h
      exact h.symm
    _ = ∫ z, marginal f z := integral_prod_symm _ hi

private lemma integral_empty_dimension (f : (Fin 0 → ℝ) → ℝ) : (∫ x, f x) = f 0 := by
  rw [integral_unique]
  have hm : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ).toReal = 1
    simp
  rw [hm, one_smul]
  congr 1
  exact Subsingleton.elim _ _

/-- Finite-dimensional midpoint Prekopa-Leindler for positive continuous Gaussian-dominated densities, including dimension zero. -/
lemma midpoint_gaussian_dominated (n : ℕ) :
    ∀ (f g h : (Fin n → ℝ) → ℝ),
      PositiveGaussianDensity n f → PositiveGaussianDensity n g → PositiveGaussianDensity n h →
      (∀ x y, Real.sqrt (f x * g y) ≤ h (fun i => (x i + y i) / 2)) →
      Real.sqrt ((∫ x, f x) * (∫ x, g x)) ≤ ∫ x, h x := by
  induction n with
  | zero =>
    intro f g h _ _ _ hmid
    rw [integral_empty_dimension, integral_empty_dimension, integral_empty_dimension]
    have hm := hmid 0 0
    convert hm using 1
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro f g h hf hg hh hmid
    rw [integral_eq_integral_marginal hf.integrable,
      integral_eq_integral_marginal hg.integrable, integral_eq_integral_marginal hh.integrable]
    apply ih _ _ _ hf.marginal hg.marginal hh.marginal
    intro x y
    apply NumStability.PrekopaLeindler.OneDimensional.midpoint
      (fun t => f (Fin.cons t x)) (fun t => g (Fin.cons t y))
      (fun t => h (Fin.cons t (fun i => (x i + y i) / 2)))
      (hf.continuous.comp (continuous_cons.comp (continuous_id.prodMk continuous_const)))
      (hg.continuous.comp (continuous_cons.comp (continuous_id.prodMk continuous_const)))
      (hf.integrable_section x) (hg.integrable_section y)
      (hh.integrable_section _) (fun _ => hf.positive _) (fun _ => hg.positive _)
    intro u v
    have heq : (fun i : Fin (n + 1) => (Fin.cons u x i + Fin.cons v y i) / 2) =
        Fin.cons ((u + v) / 2) (fun i => (x i + y i) / 2) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simpa only [heq] using hmid (Fin.cons u x) (Fin.cons v y)

end NumStability.PrekopaLeindler.GaussianDominated
