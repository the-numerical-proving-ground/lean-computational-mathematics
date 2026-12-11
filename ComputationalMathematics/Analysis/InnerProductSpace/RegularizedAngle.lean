import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Smooth regularized angle and its true tangential derivative bound

For 0≤a<1 the actual function arccos(a*inner(u,y)) is smooth near every
unit y when u is unit. The actual derivative is bounded by the ambient
norm on vectors perpendicular to y, by a genuine projection calculation.
-/
noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace NumStability.Analysis.InnerProductSpace.RegularizedAngle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The angle `arccos (a * ⟪u, y⟫)` between `u` and `y`, regularized by the factor `a`. -/
def regularizedAngle (u : V) (a : ℝ) (y : V) : ℝ := Real.arccos (a * inner ℝ u y)

theorem abs_argument_lt_one (u y : V) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) : |a * inner ℝ u y| < 1 := by
  calc
    |a * inner ℝ u y| = a * |inner ℝ u y| := by rw [abs_mul, abs_of_nonneg ha]
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by
      simpa only [hu, hy, one_mul] using abs_real_inner_le_norm u y) ha
    _ = a := mul_one a
    _ < 1 := ha1

theorem contDiffAt_regularizedAngle (u y : V) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    ContDiffAt ℝ ∞ (regularizedAngle u a) y := by
  have ht := abs_lt.mp (abs_argument_lt_one u y hu hy a ha ha1)
  exact (Real.contDiffAt_arccos (ne_of_gt ht.1) (ne_of_lt ht.2)).comp y
    ((a • innerSL ℝ u).contDiff.contDiffAt)

theorem hasFDerivAt_regularizedAngle (u y : V) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    HasFDerivAt (regularizedAngle u a)
      (-(1 / Real.sqrt (1 - (a * inner ℝ u y) ^ 2)) • (a • innerSL ℝ u)) y := by
  have ht := abs_lt.mp (abs_argument_lt_one u y hu hy a ha ha1)
  exact (Real.hasDerivAt_arccos (ne_of_gt ht.1) (ne_of_lt ht.2)).comp_hasFDerivAt y
    (a • innerSL ℝ u).hasFDerivAt

/-- Actual orthogonal projection gives the sharpened Cauchy bound. -/
theorem tangent_inner_sq_le (u y v : V) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (hv : inner ℝ y v = 0) :
    (inner ℝ u v) ^ 2 ≤ (1 - (inner ℝ u y) ^ 2) * ‖v‖ ^ 2 := by
  let s := inner ℝ u y
  let w := u - s • y
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have huy : inner ℝ u y = s := rfl
  have hyu : inner ℝ y u = s := by rw [real_inner_comm, huy]
  have hwv : inner ℝ w v = inner ℝ u v := by
    simp only [w, inner_sub_left, real_inner_smul_left, hv, mul_zero, sub_zero]
  have hww : inner ℝ w w = 1 - s ^ 2 := by
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, huu, hyy, huy, hyu]
    ring
  have h := real_inner_mul_inner_self_le w v
  rw [hwv, hww, real_inner_self_eq_norm_sq] at h
  simpa only [sq, s] using h

/-- The true chain-rule scalar derivative has norm at most the tangent speed. -/
theorem tangent_scalar_derivative_le (u y v : V) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (hv : inner ℝ y v = 0) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    |-(1 / Real.sqrt (1 - (a * inner ℝ u y) ^ 2)) * (a * inner ℝ u v)| ≤ ‖v‖ := by
  let s := inner ℝ u y
  let r := inner ℝ u v
  let D := Real.sqrt (1 - (a * s) ^ 2)
  have ht := abs_lt.mp (abs_argument_lt_one u y hu hy a ha ha1)
  have hp : 0 < 1 - (a * s) ^ 2 := by
    have h := mul_pos (show 0 < 1 - a * s by linarith [ht.2])
      (show 0 < 1 + a * s by linarith [ht.1])
    nlinarith
  have hD : 0 < D := Real.sqrt_pos.mpr hp
  have hDsq : D ^ 2 = 1 - (a * s) ^ 2 := Real.sq_sqrt hp.le
  have haSq : a ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ 1 + a by linarith)]
  have hc := mul_le_mul_of_nonneg_left (tangent_inner_sq_le u y v hu hy hv) (sq_nonneg a)
  have hslack := mul_nonneg (show 0 ≤ 1 - a ^ 2 by linarith) (sq_nonneg ‖v‖)
  have hnum : (a * r) ^ 2 ≤ (1 - (a * s) ^ 2) * ‖v‖ ^ 2 := by
    dsimp only [s, r]
    nlinarith [hc, hslack]
  have hnum' : |a * r| ≤ D * ‖v‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hD.le (norm_nonneg v))).mp
    simpa only [sq_abs, mul_pow, hDsq] using hnum
  change |-(1 / D) * (a * r)| ≤ ‖v‖
  have heq : |-(1 / D) * (a * r)| = |a * r| / D := by
    rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hD]
    ring
  rw [heq]
  exact (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hnum')

/-- The actual Fréchet derivative obeys the actual tangential norm bound. -/
theorem fderiv_tangent_le (u y v : V) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (hv : inner ℝ y v = 0) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    |fderiv ℝ (regularizedAngle u a) y v| ≤ ‖v‖ := by
  rw [(hasFDerivAt_regularizedAngle u y hu hy a ha ha1).fderiv]
  exact tangent_scalar_derivative_le u y v hu hy hv a ha ha1

end NumStability.Analysis.InnerProductSpace.RegularizedAngle
