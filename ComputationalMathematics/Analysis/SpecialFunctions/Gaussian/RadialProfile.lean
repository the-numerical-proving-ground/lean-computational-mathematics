import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Power roots of Gaussian radial primitives

The primitive of `r^k exp(-r²/2)` controls a radial profile in effective dimension
`k + 1`. Taking the dimension root and clipping negative radii gives an explicit
Lipschitz profile. A mass bound at radius `sqrt(k + 1)` bounds its normalized
Lipschitz scale by `exp(1/2)`, without a Gamma-function estimate.
-/

noncomputable section
open MeasureTheory
open scoped NNReal

namespace NumStability.GaussianRadial

/-- A concrete lower bound for every positive-dimensional Gaussian radial primitive. -/
lemma radialIntegral_lower (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-(r ^ 2) / 2) * (r ^ (k + 1) / (k + 1)) ≤
      ∫ t in (0 : ℝ)..r, t ^ k * Real.exp (-(t ^ 2) / 2) := by
  have hf : IntervalIntegrable
      (fun t : ℝ => Real.exp (-(r ^ 2) / 2) * t ^ k) volume 0 r :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-(r ^ 2) / 2) * t ^ k)).intervalIntegrable 0 r
  have hg : IntervalIntegrable
      (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2) / 2)) volume 0 r :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2) / 2))).intervalIntegrable 0 r
  have hmono := intervalIntegral.integral_mono_on hr hf hg (fun t ht => by
    have hsq : t ^ 2 ≤ r ^ 2 := by nlinarith [ht.1, ht.2]
    have he : Real.exp (-(r ^ 2) / 2) ≤ Real.exp (-(t ^ 2) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (pow_nonneg ht.1 k))
  simpa only [intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero] using hmono

/-- The root of a radial primitive has a uniform derivative bound from its
pointwise lower bound. This algebraic statement retains every real dimension n >= 1. -/
private lemma radialRootDerivative_le {n r w F : ℝ} (hn : 1 ≤ n) (hr : 0 < r)
    (hw : 0 < w) (hF : w / n * r ^ n ≤ F) :
    F ^ (1 / n - 1) * w * r ^ (n - 1) / n ≤ (w / n) ^ (1 / n) := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  let b : ℝ := w / n
  have hb : 0 < b := div_pos hw hn0
  have hq : 1 / n - 1 ≤ 0 := by
    have hi : 1 / n ≤ 1 := (div_le_one hn0).mpr hn
    linarith
  have hbase : 0 < b * r ^ n := mul_pos hb (Real.rpow_pos_of_pos hr _)
  have hpow := Real.rpow_le_rpow_of_nonpos hbase hF hq
  have hz : n * (1 / n - 1) + (n - 1) = 0 := by field_simp; ring
  calc
    F ^ (1 / n - 1) * w * r ^ (n - 1) / n =
        F ^ (1 / n - 1) * (w * r ^ (n - 1) / n) := by ring
    _ ≤ (b * r ^ n) ^ (1 / n - 1) * (w * r ^ (n - 1) / n) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (b ^ (1 / n - 1) * b) *
        (r ^ (n * (1 / n - 1)) * r ^ (n - 1)) := by
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg hr.le n), ← Real.rpow_mul hr.le]
      dsimp [b]
      ring
    _ = b ^ ((1 / n - 1) + 1) * r ^ (n * (1 / n - 1) + (n - 1)) := by
      rw [Real.rpow_add_one hb.ne', Real.rpow_add hr]
    _ = (w / n) ^ (1 / n) := by rw [hz, Real.rpow_zero, mul_one]; congr 1; ring

/-- The Gaussian radial primitive with power `k`, based at radius zero. -/
def radialPrimitive (k : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, t ^ k * Real.exp (-(t ^ 2) / 2)

/-- The `(k + 1)`-st real power root of a scaled radial primitive.
The estimates below use nonnegative radii. -/
def radialRoot (k : ℕ) (a r : ℝ) : ℝ :=
  (a * radialPrimitive k r) ^ (1 / ((k : ℝ) + 1))

/-- The radial primitive has the actual Gaussian radial integrand as derivative. -/
lemma radialPrimitive_hasDerivAt (k : ℕ) (r : ℝ) :
    HasDerivAt (radialPrimitive k) (r ^ k * Real.exp (-(r ^ 2) / 2)) r := by
  have hc : Continuous (fun t : ℝ => t ^ k * Real.exp (-(t ^ 2) / 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The dimension root is differentiable at every positive radius. -/
lemma radialRoot_hasDerivAt (k : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (radialRoot k a)
      ((a * (r ^ k * Real.exp (-(r ^ 2) / 2))) * (1 / ((k : ℝ) + 1)) *
        (a * radialPrimitive k r) ^ (1 / ((k : ℝ) + 1) - 1)) r := by
  have hI : 0 < radialPrimitive k r := lt_of_lt_of_le (by positivity)
    (radialIntegral_lower k hr.le)
  exact ((radialPrimitive_hasDerivAt k r).const_mul a).rpow_const
    (Or.inl (mul_pos ha hI).ne')

/-- A positive normalization gives a radius-independent bound for the root derivative. -/
lemma radialRoot_derivative_bound (k : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (a * (r ^ k * Real.exp (-(r ^ 2) / 2))) * (1 / ((k : ℝ) + 1)) *
        (a * radialPrimitive k r) ^ (1 / ((k : ℝ) + 1) - 1) ≤
      (a / ((k : ℝ) + 1)) ^ (1 / ((k : ℝ) + 1)) := by
  let n : ℝ := (k : ℝ) + 1
  let w : ℝ := a * Real.exp (-(r ^ 2) / 2)
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hw : 0 < w := by dsimp [w]; positivity
  have hrn : r ^ n = r ^ (k + 1) := by
    simpa [n] using Real.rpow_natCast r (k + 1)
  have hrk : r ^ (n - 1) = r ^ k := by simp [n, Real.rpow_natCast]
  have hlo : w / n * r ^ n ≤ a * radialPrimitive k r := by
    have h := mul_le_mul_of_nonneg_left (radialIntegral_lower k hr.le) ha.le
    convert! h using 1; dsimp [w, n, radialPrimitive] at *
    · rw [hrn]
      ring
  have he : Real.exp (-(r ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hwle : w ≤ a := by dsimp [w]; nlinarith
  calc
    _ = (a * radialPrimitive k r) ^ (1 / n - 1) * w * r ^ (n - 1) / n := by
      rw [hrk]
      dsimp [w, n]
      ring
    _ ≤ (w / n) ^ (1 / n) := radialRootDerivative_le hn hr hw hlo
    _ ≤ (a / n) ^ (1 / n) := Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hwle hn0.le) (by positivity)

/-- Clipping the radius at zero extends the actual root profile Lipschitzly. -/
lemma radialRoot_lipschitz (k : ℕ) {a : ℝ} (ha : 0 < a) :
    LipschitzWith
      ⟨(a / ((k : ℝ) + 1)) ^ (1 / ((k : ℝ) + 1)), by positivity⟩
      (fun r : ℝ => radialRoot k a (max r 0)) := by
  let K : ℝ := (a / ((k : ℝ) + 1)) ^ (1 / ((k : ℝ) + 1))
  let C : ℝ≥0 := ⟨K, by dsimp [K]; positivity⟩
  let D : ℝ → ℝ := fun r =>
    (a * (r ^ k * Real.exp (-(r ^ 2) / 2))) * (1 / ((k : ℝ) + 1)) *
      (a * radialPrimitive k r) ^ (1 / ((k : ℝ) + 1) - 1)
  have hcontI : Continuous (radialPrimitive k) :=
    continuous_iff_continuousAt.mpr (fun r => (radialPrimitive_hasDerivAt k r).continuousAt)
  have hcontG : Continuous (radialRoot k a) :=
    (continuous_const.mul hcontI).rpow_const (fun _ => Or.inr (by positivity))
  have hOn : LipschitzOnWith C (radialRoot k a) (Set.Ioi 0) := by
    apply (convex_Ioi (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := D)
    · intro r hr
      exact (radialRoot_hasDerivAt k ha hr).hasDerivWithinAt
    · intro r hr
      have hr0 : 0 < r := hr
      have hI : 0 < radialPrimitive k r := lt_of_lt_of_le (by positivity)
        (radialIntegral_lower k hr.le)
      have hF : 0 < a * radialPrimitive k r := mul_pos ha hI
      have hD : 0 ≤ D r := by dsimp [D]; positivity
      apply NNReal.coe_le_coe.mp
      change ‖D r‖ ≤ K
      rw [Real.norm_eq_abs, abs_of_nonneg hD]
      exact radialRoot_derivative_bound k ha hr
  have hClosed : LipschitzOnWith C (radialRoot k a) (Set.Ici 0) := by
    simpa only [closure_Ioi] using LipschitzOnWith.closure hcontG.continuousOn hOn
  have hMax : LipschitzWith 1 (fun r : ℝ => max r 0) :=
    LipschitzWith.id.max_const 0
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ (C : ℝ) * dist (max x 0) (max y 0) :=
      hClosed.dist_le_mul (max x 0) (le_max_right x 0) (max y 0) (le_max_right y 0)
    _ ≤ (C : ℝ) * dist x y := by
      simpa only [NNReal.coe_one, one_mul] using
        mul_le_mul_of_nonneg_left (hMax.dist_le_mul x y) C.coe_nonneg

/-- A single probability-mass bound gives the dimension-free normalized scale.
This avoids any Gamma-function or Stirling estimate. -/
lemma radialRoot_scale_le_exp_half (k : ℕ) {a : ℝ} (ha : 0 < a)
    (hMass : a * radialPrimitive k (Real.sqrt ((k : ℝ) + 1)) ≤ 1) :
    Real.sqrt ((k : ℝ) + 1) *
      (a / ((k : ℝ) + 1)) ^ (1 / ((k : ℝ) + 1)) ≤ Real.exp (1 / 2) := by
  let n : ℝ := (k : ℝ) + 1
  let s : ℝ := Real.sqrt n
  let b : ℝ := a / n
  have hn : 0 < n := by dsimp [n]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hn
  have hb : 0 < b := div_pos ha hn
  have hsq : s ^ 2 = n := Real.sq_sqrt hn.le
  have hsn : s ^ n = s ^ (k + 1) := by
    simpa [n] using Real.rpow_natCast s (k + 1)
  have hlo : a * (Real.exp (-(s ^ 2) / 2) * (s ^ (k + 1) / n)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (radialIntegral_lower k hs.le) ha.le).trans hMass
  have hexp : Real.exp (n / 2) * Real.exp (-n / 2) = 1 := by
    rw [← Real.exp_add]
    have hz : n / 2 + -n / 2 = 0 := by ring
    rw [hz, Real.exp_zero]
  have hup : b * s ^ n ≤ Real.exp (n / 2) := by
    calc
      b * s ^ n = (Real.exp (n / 2) * Real.exp (-n / 2)) * (b * s ^ n) := by
        rw [hexp, one_mul]
      _ = Real.exp (n / 2) *
          (a * (Real.exp (-(s ^ 2) / 2) * (s ^ (k + 1) / n))) := by
        rw [hsq, hsn]
        dsimp [b]
        ring
      _ ≤ Real.exp (n / 2) * 1 := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
      _ = Real.exp (n / 2) := mul_one _
  have hRoot := Real.rpow_le_rpow (mul_nonneg hb.le (Real.rpow_nonneg hs.le n)) hup
    (show 0 ≤ 1 / n by positivity)
  rw [Real.mul_rpow hb.le (Real.rpow_nonneg hs.le n), ← Real.rpow_mul hs.le,
    one_div, mul_inv_cancel₀ hn.ne', Real.rpow_one, ← Real.exp_mul] at hRoot
  have he : n / 2 * n⁻¹ = 1 / 2 := by field_simp
  simpa only [he, one_div, mul_comm] using hRoot

end NumStability.GaussianRadial
