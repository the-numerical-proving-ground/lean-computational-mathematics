import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Inverse-stereographic differentials and Gram scaling

The ordinary derivative of Mathlib's inverse-stereographic formula is given at
every ambient coordinate point, then restricted to the actual perpendicular
space. Its Gram scaling is the square of the conformal factor. At zero the
derivative recovers the identity. These statements assert no volume or
isoperimetric comparison.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic.Differential

open Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An explicit continuous linear map for the actual inverse-chart derivative. -/
def stereoDifferential (p w : E) : E →L[ℝ] E :=
  (4 / (‖w‖ ^ 2 + 4) : ℝ) • ContinuousLinearMap.id ℝ E +
    ((2 / (‖w‖ ^ 2 + 4) : ℝ) • innerSL ℝ w).smulRight (p - stereoInvFunAux p w)

theorem stereoDifferential_apply (p w h : E) :
    stereoDifferential p w h =
      (4 / (‖w‖ ^ 2 + 4) : ℝ) • h +
        ((2 / (‖w‖ ^ 2 + 4)) * inner ℝ w h) • (p - stereoInvFunAux p w) := by
  simp only [stereoDifferential, add_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]

/-- The ordinary Fréchet derivative at every ambient coordinate point; the
function is precisely the existing inverse-stereographic formula. -/
theorem hasFDerivAt_stereoInvFunAux_all (p w : E) :
    HasFDerivAt (stereoInvFunAux p) (stereoDifferential p w) w := by
  have hden : ‖w‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hn := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hi := (hasFDerivAt_inv hden).comp w (hn.add (hasFDerivAt_const (4 : ℝ) w))
  have hnum := ((hasFDerivAt_const (4 : ℝ) w).smul (hasFDerivAt_id w)).add
    ((hn.sub (hasFDerivAt_const (4 : ℝ) w)).smul (hasFDerivAt_const p w))
  convert! hi.smul hnum using 1
  ext h
  simp only [stereoDifferential_apply, stereoInvFunAux, Function.comp_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply', id_eq, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.id_apply, zero_apply, sub_apply, innerSL_apply_apply, ← inv_pow, smul_add,
    smul_smul]
  module

/-- Restriction differentiates along the actual perpendicular coordinate space. -/
theorem hasFDerivAt_stereoInvFun_perp_all (p : E) (w : (ℝ ∙ p)ᗮ) :
    HasFDerivAt (fun z : (ℝ ∙ p)ᗮ => stereoInvFunAux p (z : E))
      ((stereoDifferential p (w : E)).comp (ℝ ∙ p)ᗮ.subtypeL) w := by
  exact (hasFDerivAt_stereoInvFunAux_all p (w : E)).comp w
    ((ℝ ∙ p)ᗮ.subtypeL.hasFDerivAt)

/-- The correction's tangential pairing follows from the actual chart formula. -/
theorem tangent_correction_inner (p : E) (_hp : ‖p‖ = 1)
    (w h : (ℝ ∙ p)ᗮ) :
    inner ℝ (h : E) (p - stereoInvFunAux p (w : E)) =
      -(4 / (‖(w : E)‖ ^ 2 + 4)) * inner ℝ (w : E) (h : E) := by
  have hhp : inner ℝ (h : E) p = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp h.property
  simp only [inner_sub_right, stereoInvFunAux, real_inner_smul_right,
    inner_add_right, hhp, mul_zero, add_zero, zero_sub]
  rw [real_inner_comm (h : E) (w : E)]
  ring

/-- The correction's squared length is forced by the actual unit-sphere image. -/
theorem correction_inner_self (p : E) (hp : ‖p‖ = 1) (w : (ℝ ∙ p)ᗮ) :
    inner ℝ (p - stereoInvFunAux p (w : E)) (p - stereoInvFunAux p (w : E)) =
      16 / (‖(w : E)‖ ^ 2 + 4) := by
  have hden : ‖(w : E)‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hpw : inner ℝ p (w : E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hff : inner ℝ (stereoInvFunAux p (w : E)) (stereoInvFunAux p (w : E)) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hf := stereoInvFunAux_mem hp w.property
    rw [Metric.mem_sphere, dist_zero_right] at hf
    rw [hf]
    norm_num
  have hpf : inner ℝ p (stereoInvFunAux p (w : E)) =
      (‖(w : E)‖ ^ 2 + 4)⁻¹ * (‖(w : E)‖ ^ 2 - 4) := by
    simp only [stereoInvFunAux, real_inner_smul_right, inner_add_right,
      hpw, mul_zero, zero_add, real_inner_self_eq_norm_sq, hp, one_pow, mul_one]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    hp, hpf, real_inner_comm p (stereoInvFunAux p (w : E)), hpf, hff]
  field_simp [hden]
  ring

/-- Actual derivative Gram scaling at every perpendicular coordinate point. -/
theorem stereoDifferential_gram (p : E) (hp : ‖p‖ = 1)
    (w h l : (ℝ ∙ p)ᗮ) :
    inner ℝ (stereoDifferential p (w : E) (h : E))
      (stereoDifferential p (w : E) (l : E)) =
      (4 / (‖(w : E)‖ ^ 2 + 4) : ℝ) ^ 2 * inner ℝ (h : E) (l : E) := by
  have hden : ‖(w : E)‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  rw [stereoDifferential_apply, stereoDifferential_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [tangent_correction_inner p hp w h,
    real_inner_comm (l : E) (p - stereoInvFunAux p (w : E)),
    tangent_correction_inner p hp w l, correction_inner_self p hp w]
  field_simp [hden]
  ring

/-- The Gram identity is about the actual fderiv of the pinned inverse chart. -/
theorem fderiv_stereoInvFun_perp_gram (p : E) (hp : ‖p‖ = 1)
    (w h l : (ℝ ∙ p)ᗮ) :
    inner ℝ ((fderiv ℝ (fun z : (ℝ ∙ p)ᗮ => stereoInvFunAux p (z : E)) w) h)
      ((fderiv ℝ (fun z : (ℝ ∙ p)ᗮ => stereoInvFunAux p (z : E)) w) l) =
      (4 / (‖(w : E)‖ ^ 2 + 4) : ℝ) ^ 2 * inner ℝ (h : E) (l : E) := by
  rw [(hasFDerivAt_stereoInvFun_perp_all p w).fderiv]
  exact stereoDifferential_gram p hp w h l

/-- At zero this recovers the pinned actual derivative calibration. -/
theorem stereoDifferential_zero (p : E) :
    stereoDifferential p 0 = ContinuousLinearMap.id ℝ E :=
  (hasFDerivAt_stereoInvFunAux_all p 0).unique (hasFDerivAt_stereoInvFunAux p)

end NumStability.Geometry.Sphere.Stereographic.Differential

end
