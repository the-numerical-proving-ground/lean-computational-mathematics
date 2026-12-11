import ComputationalMathematics.HDP.Metric.Lipschitz.Euclidean
import Mathlib.Tactic

/-!
# Algebraic seminorms on coordinate cubes

Restriction to the signed coordinate cube detects every nonnegative global
Lipschitz and Euclidean domination bound, without a continuity premise.
-/

noncomputable section

namespace NumStability.HDP.Metric.LipschitzConstants

open NumStability.HDP.Metric.LipschitzConstants

/-- The coordinate cube `[-1, 1]ⁿ`: points of Euclidean space all of whose coordinates have absolute
value at most one. -/
abbrev CoordinateCube (n : ℕ) :=
  {x : EuclideanSpace ℝ (Fin n) // ∀ i, |x i| ≤ 1}

/-- The cube already detects every global domination bound of an algebraic
    seminorm. No continuity or finite domination premise is assumed. -/
theorem seminorm_cube_admissible_eq_domination {n : ℕ}
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    nonnegativeAdmissible (fun x : CoordinateCube n => p x.val) =
      nonnegativeDominationBounds p := by
  ext L
  constructor
  · intro hL
    refine ⟨hL.1, ?_⟩
    intro x
    have hden : 0 < ‖x‖ + 1 := by positivity
    let r : ℝ := 1 / (‖x‖ + 1)
    have hrpos : 0 < r := one_div_pos.mpr hden
    have hrcancel : r * (‖x‖ + 1) = 1 := by
      dsimp [r]
      exact one_div_mul_cancel hden.ne'
    have hrnorm : r * ‖x‖ ≤ 1 := by nlinarith
    have hrx : ∀ i, |(r • x) i| ≤ 1 := by
      intro i
      have hcoord : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      change |r * x i| ≤ 1
      rw [abs_mul, abs_of_pos hrpos]
      exact (mul_le_mul_of_nonneg_left hcoord hrpos.le).trans hrnorm
    have hzero : ∀ i : Fin n, |(0 : EuclideanSpace ℝ (Fin n)) i| ≤ 1 := by
      intro i
      simp
    have hineq := hL.2 (⟨r • x, hrx⟩ : CoordinateCube n)
      (⟨0, hzero⟩ : CoordinateCube n)
    change dist (p (r • x)) (p 0) ≤ L * dist (r • x) 0 at hineq
    have hscaled : r * p x ≤ L * (r * ‖x‖) := by
      calc
        r * p x = dist (p (r • x)) (p 0) := by
          rw [map_zero, dist_zero_right, Real.norm_eq_abs,
            abs_of_nonneg (apply_nonneg p (r • x)), map_smul_eq_mul,
            Real.norm_eq_abs, abs_of_pos hrpos]
        _ ≤ L * dist (r • x) 0 := hineq
        _ = L * (r * ‖x‖) := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
    apply (mul_le_mul_iff_left₀ hrpos).mp
    calc
      p x * r = r * p x := by ring
      _ ≤ L * (r * ‖x‖) := hscaled
      _ = (L * ‖x‖) * r := by ring
  · intro hL
    have hGlobal : L ∈ nonnegativeAdmissible
        (p : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [nonnegative_seminorm_sets_eq p]
      exact hL
    refine ⟨hGlobal.1, ?_⟩
    intro x y
    exact hGlobal.2 x.val y.val

theorem seminorm_cube_admissible_eq_global {n : ℕ}
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    nonnegativeAdmissible (fun x : CoordinateCube n => p x.val) =
      nonnegativeAdmissible (p : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [seminorm_cube_admissible_eq_domination p, nonnegative_seminorm_sets_eq p]

end NumStability.HDP.Metric.LipschitzConstants

end