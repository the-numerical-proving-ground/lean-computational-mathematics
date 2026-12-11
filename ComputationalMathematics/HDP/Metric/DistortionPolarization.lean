import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Polarization estimates from actual squared-distance distortion

Three squared-distance errors bound the corresponding centered real inner
product error. The finite-set corollary uses a map defined only on that set
and an arbitrary point of the set as its basepoint. No linearity, continuity
or ambient extension of the map is required.

These local estimates do not assert a dimension lower bound or construct a
rounded encoder. Those are separate mathematical obligations.
-/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace NumStability.HDP.Metric.DistortionPolarization

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Polarization converts the three actual norm-square error bounds into
the corresponding real inner-product error bound. -/
theorem inner_error_le_of_norm_sq_errors (η : ℝ) (x y : E) (u v : F)
    (hx : |‖u‖ ^ 2 - ‖x‖ ^ 2| ≤ η * ‖x‖ ^ 2)
    (hy : |‖v‖ ^ 2 - ‖y‖ ^ 2| ≤ η * ‖y‖ ^ 2)
    (hxy : |‖u - v‖ ^ 2 - ‖x - y‖ ^ 2| ≤ η * ‖x - y‖ ^ 2) :
    |⟪u, v⟫_ℝ - ⟪x, y⟫_ℝ| ≤
      (η / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x - y‖ ^ 2) := by
  rcases abs_le.mp hx with ⟨hxlo, hxhi⟩
  rcases abs_le.mp hy with ⟨hylo, hyhi⟩
  rcases abs_le.mp hxy with ⟨hxylo, hxyhi⟩
  have hp := norm_sub_sq_real u v
  have hq := norm_sub_sq_real x y
  apply abs_le.mpr
  constructor <;> nlinarith only [hxlo, hxhi, hylo, hyhi, hxylo, hxyhi, hp, hq]

/-- The actual three two-sided squared distortion inequalities imply the
polarization bound, with their original nonnegative distortion parameter. -/
theorem inner_error_le_of_squared_distortion (η : ℝ) (_hη : 0 ≤ η)
    (x y : E) (u v : F)
    (hx : (1 - η) * ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ (1 + η) * ‖x‖ ^ 2)
    (hy : (1 - η) * ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ (1 + η) * ‖y‖ ^ 2)
    (hxy : (1 - η) * ‖x - y‖ ^ 2 ≤ ‖u - v‖ ^ 2 ∧
      ‖u - v‖ ^ 2 ≤ (1 + η) * ‖x - y‖ ^ 2) :
    |⟪u, v⟫_ℝ - ⟪x, y⟫_ℝ| ≤
      (η / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x - y‖ ^ 2) := by
  apply inner_error_le_of_norm_sq_errors η x y u v
  · apply abs_le.mpr
    constructor <;> nlinarith only [hx.1, hx.2]
  · apply abs_le.mpr
    constructor <;> nlinarith only [hy.1, hy.2]
  · apply abs_le.mpr
    constructor <;> nlinarith only [hxy.1, hxy.2]

/-- An arbitrary map on an actual finite set satisfies the centered estimate
at every basepoint in that set. The map need not extend to the ambient space. -/
theorem finiteMap_centered_inner_error (S : Finset E) (f : S → F)
    (η : ℝ) (hη : 0 ≤ η)
    (hDist : ∀ p q : S,
      (1 - η) * ‖(p : E) - (q : E)‖ ^ 2 ≤ ‖f p - f q‖ ^ 2 ∧
      ‖f p - f q‖ ^ 2 ≤ (1 + η) * ‖(p : E) - (q : E)‖ ^ 2)
    (a x y : S) :
    |⟪f x - f a, f y - f a⟫_ℝ -
        ⟪(x : E) - (a : E), (y : E) - (a : E)⟫_ℝ| ≤
      (η / 2) * (‖(x : E) - (a : E)‖ ^ 2 +
        ‖(y : E) - (a : E)‖ ^ 2 + ‖(x : E) - (y : E)‖ ^ 2) := by
  have hsource : ((x : E) - (a : E)) - ((y : E) - (a : E)) =
      (x : E) - (y : E) := by abel
  have htarget : (f x - f a) - (f y - f a) = f x - f y := by abel
  have hpairs :
      (1 - η) * ‖((x : E) - (a : E)) - ((y : E) - (a : E))‖ ^ 2 ≤
          ‖(f x - f a) - (f y - f a)‖ ^ 2 ∧
        ‖(f x - f a) - (f y - f a)‖ ^ 2 ≤
          (1 + η) * ‖((x : E) - (a : E)) - ((y : E) - (a : E))‖ ^ 2 := by
    simpa only [hsource, htarget] using hDist x y
  have h := inner_error_le_of_squared_distortion η hη
    ((x : E) - (a : E)) ((y : E) - (a : E)) (f x - f a) (f y - f a)
    (hDist x a) (hDist y a) hpairs
  simpa only [hsource] using h

end NumStability.HDP.Metric.DistortionPolarization
