import ComputationalMathematics.Analysis.Calculus.QuadraticLowerBound
import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Strong convexity from a second Fréchet derivative lower bound

The global tangent quadratic bounds at a convex combination combine to give
Mathlib's strong-convexity inequality. The result holds in every real normed
space for any real lower-bound parameter, without continuity of second derivatives.
-/

noncomputable section
namespace NumStability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A global diagonal second-derivative lower bound gives strong convexity. -/
theorem strongConvexOn_of_second_fderiv (U : E → ℝ) (κ : ℝ)
    (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    StrongConvexOn Set.univ κ U := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x+b • y
  have hx : x-z = b • (x-y) := by
    dsimp [z]
    rw [show a = 1-b by linarith]
    module
  have hy : y-z = -a • (x-y) := by
    dsimp [z]
    rw [show b = 1-a by linarith]
    module
  have qx := NumStability.quadratic_lower_bound_of_second_fderiv U κ hU hDU hκ z (x-z)
  have qy := NumStability.quadratic_lower_bound_of_second_fderiv U κ hU hDU hκ z (y-z)
  rw [show z+(x-z)=x by abel] at qx
  rw [show z+(y-z)=y by abel] at qy
  have hd : a*fderiv ℝ U z (x-z)+b*fderiv ℝ U z (y-z)=0 := by
    rw [hx, hy, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have hn : a*‖x-z‖^2+b*‖y-z‖^2=a*b*‖x-y‖^2 := by
    rw [hx, hy, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hb, abs_neg, abs_of_nonneg ha]
    calc
      _ = a*b*(a+b)*‖x-y‖^2 := by ring
      _ = _ := by rw [hab]; ring
  have hc : a*(U z+fderiv ℝ U z (x-z)+κ/2*‖x-z‖^2)+
      b*(U z+fderiv ℝ U z (y-z)+κ/2*‖y-z‖^2) = U z+κ/2*a*b*‖x-y‖^2 := by
    calc
      _ = (a+b)*U z+(a*fderiv ℝ U z (x-z)+b*fderiv ℝ U z (y-z))+
          κ/2*(a*‖x-z‖^2+b*‖y-z‖^2) := by ring
      _ = _ := by rw [hab,hd,hn]; ring
  have h := add_le_add (mul_le_mul_of_nonneg_left qx ha) (mul_le_mul_of_nonneg_left qy hb)
  rw [hc] at h
  change U z ≤ a*U x+b*U y-a*b*(κ/2*‖x-y‖^2)
  nlinarith

end NumStability
