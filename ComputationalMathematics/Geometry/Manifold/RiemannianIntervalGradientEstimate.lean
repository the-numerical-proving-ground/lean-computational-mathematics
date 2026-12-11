import ComputationalMathematics.Geometry.Manifold.RiemannianLipschitzCurveEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interval oscillation controlled by actual derivative energy

Actual scalar FTC and the already-proved scalar integral
Cauchy--Schwarz theorem give endpoint and integrated oscillation estimates.
The derivative and its interval continuity are ordinary calculus inputs;
no variance, Poincare, kernel or completion estimate is assumed. These are
one-dimensional ingredients for a subsequent finite-box/Fubini proof, not
a global Riemannian Poincare theorem. Degenerate intervals are included.
-/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology
namespace NumStability.Geometry.Manifold.RiemannianIntervalGradientEstimate

open RiemannianLipschitzCurveEnergy

/-- The actual endpoint difference is controlled by the literal derivative
square integral on the same interval. The FTC input is proved differentiability,
not a supplied energy-distance inequality. -/
theorem sub_sq_le_length_mul_integral_sq {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t) :
    (f b - f a) ^ 2 ≤ (b - a) * ∫ t in Icc a b, v t ^ 2 := by
  have hi : IntervalIntegrable v volume a b := hv.intervalIntegrable_of_Icc hab
  have ht : ∫ t in Icc a b, v t = f b - f a := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f) (f' := v) (a := a) (b := b) (by simpa only [uIcc_of_le hab] using hd) hi
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h
    exact h
  rw [← ht]
  exact sq_integral_le_interval_integral_sq hab hv.integrableOn_Icc
    (hv.pow 2).integrableOn_Icc

/-- Any two points in the interval have an oscillation bounded by the FULL
interval derivative energy; no ordering of the two points is required. -/
theorem pairwise_sub_sq_le {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f y - f x) ^ 2 ≤ (b - a) * ∫ t in Icc a b, v t ^ 2 := by
  have hordered (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      (f y - f x) ^ 2 ≤ (b - a) * ∫ t in Icc a b, v t ^ 2 := by
    have hsub : Icc x y ⊆ Icc a b := fun _ ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    have hsmall := sub_sq_le_length_mul_integral_sq hxy (hv.mono hsub)
      (fun t ht => hd t (hsub ht))
    have hmono : (∫ t in Icc x y, v t ^ 2) ≤ ∫ t in Icc a b, v t ^ 2 := by
      apply setIntegral_mono_set (hv.pow 2).integrableOn_Icc
      · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
      · exact Filter.Eventually.of_forall hsub
    have hlen : y - x ≤ b - a := by linarith [hx.1, hy.2]
    exact hsmall.trans (mul_le_mul hlen hmono
      (integral_nonneg fun _ => sq_nonneg _) (sub_nonneg.mpr hab))
  rcases le_total x y with hxy | hyx
  · exact hordered x y hx hy hxy
  · have h := hordered y x hy hx hyx
    nlinarith only [h]

/-- Integrated squared oscillation about ANY actual point of the interval.
The function integrability is derived from its actual derivative. -/
theorem integral_sub_sq_le {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
    {c : ℝ} (hc : c ∈ Icc a b) :
    (∫ t in Icc a b, (f t - f c) ^ 2) ≤
      (b - a) ^ 2 * ∫ t in Icc a b, v t ^ 2 := by
  have hf : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun t => (f t - f c) ^ 2) (Icc a b) :=
    (hf.sub continuousOn_const).pow 2 |>.integrableOn_Icc
  have hk : IntegrableOn (fun _ : ℝ => (b - a) * ∫ t in Icc a b, v t ^ 2) (Icc a b) :=
    continuousOn_const.integrableOn_Icc
  have h := setIntegral_mono_on hi hk measurableSet_Icc
    (fun t ht => pairwise_sub_sq_le hab hv hd hc ht)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab] at h
  simp only [smul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- The double interval oscillation estimate is a direct finite-volume
consequence. This is the scalar input for replacing one coordinate at a time
and applying actual finite-product Fubini in a box. -/
theorem double_integral_sub_sq_le {f v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t) :
    (∫ c in Icc a b, ∫ t in Icc a b, (f t - f c) ^ 2) ≤
      (b - a) ^ 3 * ∫ t in Icc a b, v t ^ 2 := by
  have hk : IntegrableOn (fun _ : ℝ => (b - a) ^ 2 * ∫ t in Icc a b, v t ^ 2) (Icc a b) :=
    continuousOn_const.integrableOn_Icc
  have h := integral_mono_of_nonneg
    (μ := volume.restrict (Icc a b))
    (f := fun c => ∫ t in Icc a b, (f t - f c) ^ 2)
    (Filter.Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) hk
    ((ae_restrict_mem measurableSet_Icc).mono fun c hc => integral_sub_sq_le hab hv hd hc)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab] at h
  simp only [smul_eq_mul] at h
  exact h.trans_eq (by ring)

end NumStability.Geometry.Manifold.RiemannianIntervalGradientEstimate
