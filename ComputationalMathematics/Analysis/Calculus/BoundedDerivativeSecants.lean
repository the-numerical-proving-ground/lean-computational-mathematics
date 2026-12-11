import ComputationalMathematics.Analysis.Calculus.FirstOrderTaylor
import Mathlib.Analysis.Calculus.DSlope

/-!
# Genuine scalar secant bounds from bounded Lipschitz derivatives

The pinned dslope includes the true derivative on the
diagonal. Ordinary mean value and the actual first-order Taylor remainder
give uniform secant bounds and a quantitative derivative error at every point.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology NNReal

namespace NumStability.Analysis.Calculus.BoundedDerivativeSecants

/-- The actual derivative-extended scalar slope has its literal diagonal
and quotient values, without discarding equal scalar inputs. -/
theorem dslope_formula (φ : ℝ → ℝ) (x y : ℝ) :
    dslope φ x y = if y=x then deriv φ x else (φ y-φ x)/(y-x) := by
  classical
  by_cases h : y=x
  · subst y
    simp only [dslope_same, ite_true]
  · rw [ite_eq_right h, dslope_of_ne φ h, slope_def_field]

/-- Genuine bounded scalar derivatives give the same bound on EVERY
actual derivative-extended secant, including the diagonal and zero bound. -/
theorem dslope_abs_le (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K) (x y : ℝ) :
    |dslope φ x y| ≤ K := by
  have hLip : LipschitzWith ⟨K,hK⟩ φ := by
    apply lipschitzWith_of_nnNorm_deriv_le hφ
    intro z
    change ‖deriv φ z‖ ≤ K
    simpa only [Real.norm_eq_abs] using hb z
  by_cases h : y=x
  · subst y
    simpa only [dslope_same] using hb x
  · rw [dslope_of_ne φ h, slope_def_field, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mpr
    simpa only [Real.dist_eq, NNReal.coe_mk] using! hLip.dist_le_mul y x

/-- The actual first-order Taylor remainder gives a linear secant error
in the original scalar norm, with the true derivative on the diagonal. -/
theorem dslope_error_le (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ)) (x y : ℝ) :
    |dslope φ x y - deriv φ x| ≤ (L : ℝ)* |y-x| := by
  by_cases h : y=x
  · subst y
    simp only [dslope_same, sub_self, abs_zero, mul_zero, le_refl]
  · have ht := NumStability.firstOrderTaylorError_le_of_lipschitzDeriv φ (deriv φ)
      (L : ℝ) x y L.property (fun z => (hφ z).hasDerivAt)
      (fun v w => by simpa only [Real.dist_eq] using hL.dist_le_mul v w)
    rw [dslope_of_ne φ h, slope_def_field]
    have he : (φ y-φ x)/(y-x)-deriv φ x =
        (φ y-(φ x+deriv φ x*(y-x)))/(y-x) := by
      field_simp [sub_ne_zero.mpr h]
      ring
    rw [he, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mpr
    calc
      _ ≤ (L : ℝ)*(y-x)^2 := ht
      _ = (L : ℝ)* |y-x| * |y-x| := by rw [mul_assoc, ← pow_two, sq_abs]

end NumStability.Analysis.Calculus.BoundedDerivativeSecants
