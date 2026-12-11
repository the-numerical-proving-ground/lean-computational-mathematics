import ComputationalMathematics.Analysis.Calculus.FiniteCoordinateReplacement
import ComputationalMathematics.MeasureTheory.FiniteProductCoordinateSwap
import ComputationalMathematics.Geometry.Manifold.RiemannianIntervalGradientEstimate
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Actual finite-box oscillation controlled by coordinate derivative energy

The measure is literally the finite product of Lebesgue restrictions to the
coordinate intervals. Actual compactness derives every needed integrability
claim. Actual coordinate-product splitting and Fubini identify the integral
of coordinate resampling. The literal partial-coordinate swap identifies the
mixed-tuple averages. Actual one-dimensional FTC and the finite replacement
chain then give a box oscillation estimate with an explicit finite constant.
No Poincare, variance, kernel, completion or geometric profile is supplied.
Original finite Pi norms are used for actual ordinary derivatives. Empty
coordinates and degenerate intervals are included. Actual chart energy
comparison, connected chart gluing and completed-kernel rigidity remain later.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
namespace NumStability.Geometry.Manifold.FiniteBoxGradientEstimate

open NumStability.Analysis.Calculus.FiniteCoordinateReplacement
open NumStability.MeasureTheory.FiniteProductCoordinateSwap
open RiemannianIntervalGradientEstimate

/-- The literal one-coordinate restricted Lebesgue measure. -/
def intervalMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

/-- The literal closed coordinate box. -/
def coordinateBox {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Icc (a i) (b i)

/-- The actual finite product of the coordinate restrictions. -/
def boxMeasure {n : ℕ} (a b : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => intervalMeasure (a i) (b i)

private theorem compact_box {n : ℕ} (a b : Fin n → ℝ) : IsCompact (coordinateBox a b) := by
  have he : coordinateBox a b = {x | ∀ i, x i ∈ Icc (a i) (b i)} := by
    ext x
    simp only [coordinateBox, mem_pi, mem_univ, forall_const]
    rfl
  rw [he]
  exact isCompact_pi_infinite fun _ => isCompact_Icc

/-- Product restriction is actual box restriction for the original Pi Lebesgue measure. -/
theorem boxMeasure_eq_restrict {n : ℕ} (a b : Fin n → ℝ) :
    boxMeasure a b = (volume : Measure (Fin n → ℝ)).restrict (coordinateBox a b) := by
  change Measure.pi (fun i => volume.restrict (Icc (a i) (b i))) =
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
      (Set.univ.pi fun i => Icc (a i) (b i))
  exact (Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
    (fun i => Icc (a i) (b i))).symm

local instance interval_finite (a b : ℝ) : IsFiniteMeasure (intervalMeasure a b) :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top

local instance box_finite {n : ℕ} (a b : Fin n → ℝ) : IsFiniteMeasure (boxMeasure a b) := by
  unfold boxMeasure
  infer_instance

private theorem integrable_box {n : ℕ} (a b : Fin n → ℝ) {H : (Fin n → ℝ) → ℝ}
    (hH : Continuous H) : Integrable H (boxMeasure a b) := by
  rw [boxMeasure_eq_restrict]
  exact hH.continuousOn.integrableOn_compact (compact_box a b)

private theorem integrable_box_interval {n : ℕ} (a b : Fin n → ℝ) (c d : ℝ)
    {H : (Fin n → ℝ) × ℝ → ℝ} (hH : Continuous H) :
    Integrable H ((boxMeasure a b).prod (intervalMeasure c d)) := by
  rw [boxMeasure_eq_restrict]
  change Integrable H (((volume : Measure (Fin n → ℝ)).restrict (coordinateBox a b)).prod
    ((volume : Measure ℝ).restrict (Icc c d)))
  rw [Measure.prod_restrict]
  exact hH.continuousOn.integrableOn_compact ((compact_box a b).prod isCompact_Icc)

private theorem integrable_two_boxes {n : ℕ} (a b : Fin n → ℝ)
    {H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hH : Continuous H) :
    Integrable H ((boxMeasure a b).prod (boxMeasure a b)) := by
  rw [boxMeasure_eq_restrict, Measure.prod_restrict]
  exact hH.continuousOn.integrableOn_compact ((compact_box a b).prod (compact_box a b))

/-- The actual finite mass is the product of actual interval lengths, with
empty product one and degenerate interval factors zero. -/
theorem boxMeasure_real_univ {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    (boxMeasure a b).real univ = ∏ i, (b i - a i) := by
  unfold boxMeasure
  rw [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (intervalMeasure (a i) (b i)).real univ = b i - a i
  rw [intervalMeasure, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (hab i)]

private theorem split_coordinate_integral {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (i : Fin (n + 1)) (H : (Fin (n + 1) → ℝ) → ℝ)
    (hH : Integrable H (Measure.pi μ)) :
    (∫ z, H z ∂Measure.pi μ) =
      ∫ s, ∫ w, H (i.insertNth s w) ∂Measure.pi (fun j => μ (i.succAbove j)) ∂μ i := by
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp := measurePreserving_piFinSuccAbove μ i
  have hi : Integrable (fun sw : ℝ × (Fin n → ℝ) => H (i.insertNth sw.1 sw.2))
      ((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) := by
    have h := (MeasurePreserving.symm A hp).integrable_comp_of_integrable hH
    simpa only [A, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv] using! h
  calc
    _ = ∫ sw : ℝ × (Fin n → ℝ), H (i.insertNth sw.1 sw.2)
        ∂((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) := by
      simpa only [A, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
        using! ((MeasurePreserving.symm A hp).integral_comp' H).symm
    _ = _ := integral_prod _ hi

/-- Genuine coordinate-product Fubini: averaging the replacement of one
coordinate contributes exactly its actual interval length. All integrability
and the coordinate law come from the actual restricted product measure. -/
theorem integral_coordinate_average {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (hab : ∀ i, a i ≤ b i) (i : Fin (n + 1))
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : Continuous H) :
    (∫ z, (∫ s in Icc (a i) (b i), H (Function.update z i s)) ∂boxMeasure a b) =
      (b i - a i) * ∫ z, H z ∂boxMeasure a b := by
  let μ : Fin (n + 1) → Measure ℝ := fun j => intervalMeasure (a j) (b j)
  let ν : Measure (Fin (n + 1) → ℝ) := boxMeasure a b
  have hK : Integrable (fun zs : (Fin (n + 1) → ℝ) × ℝ =>
      H (Function.update zs.1 i zs.2)) (ν.prod (μ i)) :=
    integrable_box_interval a b (a i) (b i) (hH.comp (continuous_fst.update i continuous_snd))
  have hs (s : ℝ) : (∫ z, H (Function.update z i s) ∂ν) =
      (μ i).real univ * ∫ w, H (i.insertNth s w) ∂Measure.pi (fun j => μ (i.succAbove j)) := by
    have hc : Continuous (fun z : Fin (n + 1) → ℝ => H (Function.update z i s)) :=
      hH.comp (continuous_id.update i continuous_const)
    have h := split_coordinate_integral μ i (fun z => H (Function.update z i s))
      (integrable_box a b hc)
    simp only [Fin.update_insertNth, integral_const, smul_eq_mul] at h
    exact h
  have hsplit := split_coordinate_integral μ i H (integrable_box a b hH)
  calc
    _ = ∫ s, ∫ z, H (Function.update z i s) ∂ν ∂μ i := integral_integral_swap hK
    _ = ∫ s, (μ i).real univ *
        ∫ w, H (i.insertNth s w) ∂Measure.pi (fun j => μ (i.succAbove j)) ∂μ i := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hs
    _ = (μ i).real univ * ∫ z, H z ∂ν := by
      rw [integral_const_mul, ← hsplit]
      rfl
    _ = _ := by
      rw [show (μ i).real univ = b i - a i by
        exact (measureReal_restrict_apply_univ (μ := (volume : Measure ℝ))
          (Icc (a i) (b i))).trans (Real.volume_real_Icc_of_le (hab i))]

private theorem prefix_average {n : ℕ} (a b : Fin n → ℝ) (k : ℕ)
    (H : (Fin n → ℝ) → ℝ) :
    (∫ z : (Fin n → ℝ) × (Fin n → ℝ), H (coordinateMix z.1 z.2 k)
      ∂(boxMeasure a b).prod (boxMeasure a b)) =
      (boxMeasure a b).real univ * ∫ z, H z ∂boxMeasure a b := by
  have h := integral_pairSwap (fun i => intervalMeasure (a i) (b i))
    (fun i : Fin n => i.val < k) (fun z : (Fin n → ℝ) × (Fin n → ℝ) => H z.1)
  change (∫ z : (Fin n → ℝ) × (Fin n → ℝ), H (coordinateMix z.1 z.2 k)
      ∂(boxMeasure a b).prod (boxMeasure a b)) = _ at h
  have hfst : (∫ z : (Fin n → ℝ) × (Fin n → ℝ), H z.1
      ∂(boxMeasure a b).prod (boxMeasure a b)) =
      (boxMeasure a b).real univ * ∫ z, H z ∂boxMeasure a b := by
    simpa only [smul_eq_mul] using
      (integral_fun_fst (μ := boxMeasure a b) (ν := boxMeasure a b) H)
  exact h.trans hfst

private theorem prefix_integrable {n : ℕ} (a b : Fin n → ℝ) (k : ℕ)
    (H : (Fin n → ℝ) → ℝ) (hH : Integrable H (boxMeasure a b)) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => H (coordinateMix z.1 z.2 k))
      ((boxMeasure a b).prod (boxMeasure a b)) := by
  have hp := measurePreserving_pairSwap (fun i => intervalMeasure (a i) (b i))
    (fun i : Fin n => i.val < k)
  have h := hp.integrable_comp_of_integrable (hH.comp_fst (boxMeasure a b))
  exact h

/-- Actual ordinary partial derivative in the ORIGINAL finite Pi norm. -/
def coordinatePartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

private theorem partial_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) : Continuous (coordinatePartial f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem update_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t => f (Function.update z i t))
      (coordinatePartial f i (Function.update z i s)) s := by
  exact ((hf.differentiable (by simp)) (Function.update z i s)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_update z i s)

/-- Finite-box Poincare in its two-copy oscillation form, DERIVED from actual
FTC, actual coordinate changes and actual Fubini. The constant uses the actual
finite box mass; no variance or gradient inequality is an input. All finite
sizes, including zero, and all ordered (possibly degenerate) intervals occur. -/
theorem box_double_oscillation_le {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ z : (Fin n → ℝ) × (Fin n → ℝ), (f z.2 - f z.1) ^ 2
      ∂(boxMeasure a b).prod (boxMeasure a b)) ≤
      (n : ℝ) * (boxMeasure a b).real univ *
        ∑ i, (b i - a i) ^ 2 * ∫ x, (coordinatePartial f i x) ^ 2 ∂boxMeasure a b := by
  cases n with
  | zero =>
      have he : (fun z : (Fin 0 → ℝ) × (Fin 0 → ℝ) => (f z.2 - f z.1) ^ 2) = fun _ => 0 := by
        funext z
        rw [show z.2 = z.1 from Subsingleton.elim _ _]
        simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
      rw [he, integral_zero]
      simp only [Nat.cast_zero, zero_mul, le_refl]
  | succ n =>
      let ν := boxMeasure a b
      let H (i : Fin (n + 1)) : (Fin (n + 1) → ℝ) → ℝ :=
        fun z => (coordinatePartial f i z) ^ 2
      let B (i : Fin (n + 1)) : (Fin (n + 1) → ℝ) → ℝ :=
        fun z => (b i - a i) * ∫ s in Icc (a i) (b i), H i (Function.update z i s)
      have hH (i : Fin (n + 1)) : Continuous (H i) := (partial_continuous hf i).pow 2
      have hB (i : Fin (n + 1)) : Integrable (B i) ν := by
        have hK := integrable_box_interval a b (a i) (b i)
          ((hH i).comp (continuous_fst.update i continuous_snd))
        exact hK.integral_prod_left.const_mul (b i - a i)
      have hBi (i : Fin (n + 1)) :
          Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
            B i (coordinateMix z.1 z.2 i.val)) (ν.prod ν) :=
        prefix_integrable a b i.val (B i) (hB i)
      have hbound (x y : Fin (n + 1) → ℝ)
          (hx : x ∈ coordinateBox a b) (hy : y ∈ coordinateBox a b) :
          (f y - f x) ^ 2 ≤ (n + 1 : ℝ) * ∑ i, B i (coordinateMix x y i.val) := by
        have hchain : (f y - f x) ^ 2 ≤ (n + 1 : ℝ) *
            ∑ i : Fin (n + 1),
              (f (coordinateMix x y (i.val + 1)) - f (coordinateMix x y i.val)) ^ 2 := by
          let step : ℕ → ℝ := fun k =>
            (f (coordinateMix x y (k + 1)) - f (coordinateMix x y k)) ^ 2
          have hfin : (∑ i : Fin (n + 1), step i.val) =
              ∑ k ∈ Finset.range (n + 1), step k :=
            Fin.sum_univ_eq_sum_range step (n + 1)
          have hc := sub_sq_le_coordinate_replacement_sum f x y
          change (f y - f x) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) *
            (∑ k ∈ Finset.range (n + 1), step k) at hc
          rw [← hfin] at hc
          simpa only [step, Nat.cast_add, Nat.cast_one] using hc
        apply hchain.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        let z := coordinateMix x y i.val
        have hz : ∀ j, z j ∈ Icc (a j) (b j) :=
          coordinateMix_mem_pi (fun j => Icc (a j) (b j))
            (fun j => hx j (mem_univ j)) (fun j => hy j (mem_univ j)) i.val
        have hder (s : ℝ) (_hs : s ∈ Icc (a i) (b i)) := update_hasDerivAt hf z i s
        have hs := pairwise_sub_sq_le (hab i)
          (((partial_continuous hf i).comp (continuous_const.update i continuous_id)).continuousOn)
          hder (hz i) (hy i (mem_univ i))
        rw [coordinateMix_succ x y i]
        simpa only [Function.update_eq_self] using! hs
      have hmem : ∀ᵐ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ∂ν.prod ν,
          z.1 ∈ coordinateBox a b ∧ z.2 ∈ coordinateBox a b := by
        change ∀ᵐ z ∂(boxMeasure a b).prod (boxMeasure a b), _
        rw [boxMeasure_eq_restrict, Measure.prod_restrict]
        exact ae_restrict_mem ((compact_box a b).prod (compact_box a b)).measurableSet
      have hle := hmem.mono fun z hz => hbound z.1 z.2 hz.1 hz.2
      have hsum : Integrable (fun z => (n + 1 : ℝ) *
          ∑ i, B i (coordinateMix z.1 z.2 i.val)) (ν.prod ν) :=
        (integrable_finsetSum Finset.univ fun i _ => hBi i).const_mul (n + 1 : ℝ)
      have hosc : Integrable (fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
          (f z.2 - f z.1) ^ 2) (ν.prod ν) :=
        integrable_two_boxes a b (((hf.continuous.comp continuous_snd).sub
          (hf.continuous.comp continuous_fst)).pow 2)
      have h := integral_mono_ae hosc hsum hle
      have hcalc : (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
          (n + 1 : ℝ) * ∑ i, B i (coordinateMix z.1 z.2 i.val) ∂ν.prod ν) =
          (n + 1 : ℝ) * ν.real univ *
            ∑ i, (b i - a i) ^ 2 * ∫ x, H i x ∂ν := by
        have hterm (i : Fin (n + 1)) :
            (∫ z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ),
              B i (coordinateMix z.1 z.2 i.val) ∂ν.prod ν) =
              ν.real univ * ((b i - a i) ^ 2 * ∫ x, H i x ∂ν) := by
          rw [prefix_average a b i.val (B i)]
          change ν.real univ *
            (∫ z, (b i - a i) * (∫ s in Icc (a i) (b i), H i (Function.update z i s)) ∂ν) = _
          rw [integral_const_mul, integral_coordinate_average a b hab i (H i) (hH i)]
          ring
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hBi i)]
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        ring
      simp only [ν, H] at hcalc
      have hfinal := h.trans_eq hcalc
      simpa only [ν, Nat.cast_add, Nat.cast_one] using hfinal

end NumStability.Geometry.Manifold.FiniteBoxGradientEstimate
