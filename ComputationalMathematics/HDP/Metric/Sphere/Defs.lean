import ComputationalMathematics.HDP.Vector.Spherical
import ComputationalMathematics.HDP.Metric.Neighborhood
import Mathlib.Analysis.Normed.MulAction

/-!
# Spherical carriers and normalized area

The norm-level carrier retains the ambient chordal metric. Normalized area is
the radial pushforward of the existing canonical unit-sphere surface measure.
Positive radius is explicit, including on empty carriers.
-/

noncomputable section
open MeasureTheory
namespace NumStability.HDP.Metric.Sphere

/-- The actual norm-level sphere, with its induced ambient metric. -/
abbrev RadiusSphere (E : Type*) [NormedAddCommGroup E] (R : ℝ) := {x : E // ‖x‖ = R}

/-- Real Euclidean coordinates with the L2 norm. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Equality of the standard metric and norm-level unit-sphere carriers. -/
def metricToNormSphere (n : ℕ) :
    Metric.sphere (0 : Euclidean n) 1 ≃ₜ RadiusSphere (Euclidean n) 1 :=
  Homeomorph.setCongr (by
    show Metric.sphere (0 : Euclidean n) 1 = {x | ‖x‖ = 1}; ext x; change dist x 0 = 1 ↔ ‖x‖ = 1; rw [dist_zero_right])

/-- Canonical normalized area on the norm-level unit sphere. -/
def unitArea (n : ℕ) : Measure (RadiusSphere (Euclidean n) 1) :=
  Measure.map (metricToNormSphere n)
    (@NumStability.HDP.Vector.Spherical.uniformUnitSphereMeasure n)

section Carrier
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal positive radial scaling of the actual norm-level sphere, with
literal inverse scaling by R^-1. Valid even when the carriers are empty. -/
def radiusScale (R : ℝ) (hR : 0 < R) : RadiusSphere E 1 ≃ₜ RadiusSphere E R where
  toFun x := ⟨R • x.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, x.property, mul_one]⟩
  invFun y := ⟨R⁻¹ • y.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), y.property,
      inv_mul_cancel₀ hR.ne']⟩
  left_inv x := by
    apply Subtype.ext
    change R⁻¹ • (R • x.val) = x.val
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  right_inv y := by
    apply Subtype.ext
    change R • (R⁻¹ • y.val) = y.val
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop


end Carrier

/-- Normalized area on a positive-radius sphere, as an actual radial pushforward. -/
def area (n : ℕ) (R : ℝ) (hR : 0 < R) : Measure (RadiusSphere (Euclidean n) R) :=
  Measure.map (radiusScale R hR) (unitArea n)

/-- Normalized area on the radius-sqrt(n) sphere in positive dimension. -/
def sqrtDimensionArea (n : ℕ) (hn : 0 < n) :
    Measure (RadiusSphere (Euclidean n) (Real.sqrt n)) :=
  area n (Real.sqrt n) (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))

end NumStability.HDP.Metric.Sphere
