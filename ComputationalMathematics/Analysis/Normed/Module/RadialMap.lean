import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Lipschitz radial maps

A Lipschitz real radius profile vanishing at zero extends to every real normed
space with at most three times its Lipschitz constant. Normalization is zero at
the origin, so the construction and estimates include the zero vector and the
zero space without division exceptions.
-/
noncomputable section
open NormedSpace
open scoped NNReal
namespace NumStability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_normalize_le_one (x : E) : ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_normalize hx).le

private lemma norm_mul_norm_normalize_sub_le (x y : E) :
    ‖y‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ := by
  have hid : ‖y‖ • (normalize x - normalize y) =
      (‖y‖ - ‖x‖) • normalize x + (x - y) := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  calc
    ‖y‖ * ‖normalize x - normalize y‖ = ‖‖y‖ • (normalize x - normalize y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
    _ = ‖(‖y‖ - ‖x‖) • normalize x + (x - y)‖ := congrArg norm hid
    _ ≤ ‖(‖y‖ - ‖x‖) • normalize x‖ + ‖x - y‖ := norm_add_le _ _
    _ = |‖y‖ - ‖x‖| * ‖normalize x‖ + ‖x - y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |‖y‖ - ‖x‖| + ‖x - y‖ := by
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_normalize_le_one x)
    _ ≤ 2 * ‖x - y‖ := by
      have hb := abs_norm_sub_norm_le y x
      rw [norm_sub_rev] at hb
      linarith

/-- Radially extend a real profile using the zero-valued normalization at the origin. -/
def radialProfileMap (g : ℝ → ℝ) (x : E) : E := g ‖x‖ • normalize x

/-- Every real Lipschitz radius profile vanishing at zero has a dimension-free
radial extension, including zero Lipschitz scale and zero-dimensional spaces. -/
lemma lipschitzWith_radialProfileMap {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hzero : g 0 = 0) :
    LipschitzWith (3 * L) (radialProfileMap (E := E) g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hnorm := norm_normalize_le_one x
  have hdiff : |g ‖x‖ - g ‖y‖| ≤ (L : ℝ) * ‖x - y‖ := by
    have h := hg.dist_le_mul ‖x‖ ‖y‖
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) L.property)
  have hsize : |g ‖y‖| ≤ (L : ℝ) * ‖y‖ := by
    simpa [Real.dist_eq, hzero, abs_of_nonneg (norm_nonneg y)] using hg.dist_le_mul ‖y‖ 0
  have hid : radialProfileMap g x - radialProfileMap g y =
      (g ‖x‖ - g ‖y‖) • normalize x + g ‖y‖ • (normalize x - normalize y) := by
    simp only [radialProfileMap, sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, hid]
  calc
    ‖(g ‖x‖ - g ‖y‖) • normalize x + g ‖y‖ • (normalize x - normalize y)‖
        ≤ ‖(g ‖x‖ - g ‖y‖) • normalize x‖ + ‖g ‖y‖ • (normalize x - normalize y)‖ := norm_add_le _ _
    _ = |g ‖x‖ - g ‖y‖| * ‖normalize x‖ + |g ‖y‖| * ‖normalize x - normalize y‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ (L : ℝ) * ‖x - y‖ + ((L : ℝ) * ‖y‖) * ‖normalize x - normalize y‖ := by
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hnorm).trans hdiff)
        (mul_le_mul_of_nonneg_right hsize (norm_nonneg _))
    _ = (L : ℝ) * ‖x - y‖ + (L : ℝ) * (‖y‖ * ‖normalize x - normalize y‖) := by ring
    _ ≤ (L : ℝ) * ‖x - y‖ + (L : ℝ) * (2 * ‖x - y‖) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (norm_mul_norm_normalize_sub_le x y) L.property)
    _ = ((3 * L : ℝ≥0) : ℝ) * dist x y := by rw [dist_eq_norm]; simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring

/-- The radial map sends the origin to the origin for every profile. -/
@[simp] lemma radialProfileMap_zero (g : ℝ → ℝ) : radialProfileMap g (0 : E) = 0 := by
  simp [radialProfileMap]

/-- The norm of the radial image is the absolute radius profile, including the
origin when the profile vanishes there. -/
lemma norm_radialProfileMap {g : ℝ → ℝ} (hzero : g 0 = 0) (x : E) :
    ‖radialProfileMap g x‖ = |g ‖x‖| := by
  by_cases hx : x = 0
  · simp [hx, hzero]
  · rw [radialProfileMap, norm_smul, Real.norm_eq_abs, norm_normalize hx, mul_one]

end NumStability
