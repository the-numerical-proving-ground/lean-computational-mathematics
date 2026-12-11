import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# The actual stereographic conformal factor and its second derivative

The scalar is the square of the actual inverse-stereographic scale. Its
derivatives are computed from its literal norm-square formula in the original
inner product space. No derivative or curvature profile is an input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace
namespace NumStability.Analysis.Geometry.StereographicConformalFactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal round-sphere stereographic Gram factor. -/
def factor (x : E) : ℝ := (4 / (‖x‖ ^ 2 + 4)) ^ 2

/-- The actual scalar coefficient in its first derivative. -/
def slope (x : E) : ℝ := -64 / (‖x‖ ^ 2 + 4) ^ 3

/-- A closed formula for the actual first derivative, as a continuous linear map. -/
def firstDerivative (x : E) : E →L[ℝ] ℝ := slope x • innerSL ℝ x

omit [InnerProductSpace ℝ E] in
theorem factor_pos (x : E) : 0 < factor x := by
  unfold factor
  positivity

omit [InnerProductSpace ℝ E] in
theorem factor_zero : factor (0 : E) = 1 := by
  norm_num [factor]

theorem contDiff_factor : ContDiff ℝ ∞ (factor (E := E)) := by
  unfold factor
  exact (contDiff_const.div ((contDiff_norm_sq ℝ).add contDiff_const)
    (fun x => ne_of_gt (by positivity : 0 < ‖x‖ ^ 2 + 4))).pow 2

theorem contDiff_slope : ContDiff ℝ ∞ (slope (E := E)) := by
  unfold slope
  exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 3)
    (fun x => ne_of_gt (by positivity : 0 < (‖x‖ ^ 2 + 4) ^ 3))

/-- The actual first Fréchet derivative at every original point. -/
theorem hasFDerivAt_factor (x : E) : HasFDerivAt factor (firstDerivative x) x := by
  have hd : ‖x‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hi := (hasFDerivAt_inv hd).comp x (hn.add (hasFDerivAt_const (4 : ℝ) x))
  have hs := ((hasFDerivAt_const (4 : ℝ) x).mul hi).pow 2
  convert! hs using 1
  ext v
  simp [firstDerivative, slope, ContinuousLinearMap.toSpanSingleton_apply, div_eq_mul_inv]
  field_simp [hd]
  ring

theorem fderiv_factor (x : E) : fderiv ℝ factor x = firstDerivative x :=
  (hasFDerivAt_factor x).fderiv

theorem firstDerivative_zero : firstDerivative (0 : E) = 0 := by
  ext v
  change slope (0 : E) * inner ℝ (0 : E) v = 0
  simp

/-- Differentiation of the actual CLM-valued first-derivative formula at zero.
The varying coefficient's derivative multiplies innerSL zero and vanishes. -/
theorem hasFDerivAt_firstDerivative_zero :
    HasFDerivAt (firstDerivative (E := E)) (-innerSL ℝ) (0 : E) := by
  have hc := (contDiff_slope (E := E)).differentiable (by simp) (0 : E)
  have hi := (innerSL ℝ (E := E)).hasFDerivAt (x := (0 : E))
  have hs := hc.hasFDerivAt.smul hi
  convert! hs using 1
  ext u v
  change -inner ℝ u v = slope (0 : E) * inner ℝ u v +
    (fderiv ℝ (slope (E := E)) (0 : E) u) * inner ℝ (0 : E) v
  norm_num [slope]

/-- This differentiates the actual fderiv of the original literal scalar. -/
theorem hasFDerivAt_fderiv_factor_zero :
    HasFDerivAt (fderiv ℝ (factor (E := E))) (-innerSL ℝ) (0 : E) := by
  have heq : fderiv ℝ (factor (E := E)) = firstDerivative := funext fderiv_factor
  rw [heq]
  exact hasFDerivAt_firstDerivative_zero

theorem fderiv2_factor_zero :
    fderiv ℝ (fderiv ℝ (factor (E := E))) (0 : E) = -innerSL ℝ :=
  hasFDerivAt_fderiv_factor_zero.fderiv

theorem fderiv2_factor_zero_apply (u v : E) :
    fderiv ℝ (fderiv ℝ (factor (E := E))) (0 : E) u v = -inner ℝ u v := by
  rw [fderiv2_factor_zero]
  simp only [neg_apply]
  rfl

end NumStability.Analysis.Geometry.StereographicConformalFactor
