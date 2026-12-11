import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Density

/-!
# Exact stereographic chord geometry

Literal chord distances give global contraction and bounded inverse estimates, also after positive radial scaling. Closed coordinate balls have their actual lower-cap images, including radius zero.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic
open Metric Set
open scoped InnerProductSpace
open NumStability.Geometry.Sphere.Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : E)

theorem inner_inverseChart (hp : ‖p‖ = 1) (u v : (ℝ ∙ p)ᗮ) :
    inner ℝ (stereoInvFun hp u : E) (stereoInvFun hp v : E) =
      (16 * inner ℝ (u : E) (v : E) + (‖u‖ ^ 2 - 4) * (‖v‖ ^ 2 - 4)) /
        ((‖u‖ ^ 2 + 4) * (‖v‖ ^ 2 + 4)) := by
  have hdu : ‖u‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hdv : ‖v‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hup := Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property
  have hpv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp only [stereoInvFun, stereoInvFunAux, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, hup, hpv,
    real_inner_self_eq_norm_sq, hp, one_pow, mul_zero, add_zero, zero_add]
  simp only [← Submodule.norm_coe]
  field_simp [hdu, hdv]
  ring

/-- Exact squared ambient chord identity, with the already checked q factor. -/
theorem inverseChart_chord_sq (hp : ‖p‖ = 1) (u v : (ℝ ∙ p)ᗮ) :
    ‖(stereoInvFun hp u : E) - (stereoInvFun hp v : E)‖ ^ 2 =
      chartFactor u * chartFactor v * ‖u - v‖ ^ 2 := by
  have hu : ‖(stereoInvFun hp u : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (stereoInvFun hp u).property
  have hv : ‖(stereoInvFun hp v : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (stereoInvFun hp v).property
  rw [norm_sub_sq_real, hu, hv, inner_inverseChart p hp u v, norm_sub_sq_real]
  simp only [← Submodule.coe_inner, chartFactor]
  field_simp [ne_of_gt (show 0 < ‖u‖ ^ 2 + 4 by positivity),
    ne_of_gt (show 0 < ‖v‖ ^ 2 + 4 by positivity)]
  ring

theorem chartFactor_le_one (w : (ℝ ∙ p)ᗮ) : chartFactor w ≤ 1 := by
  unfold chartFactor
  apply (div_le_one (by positivity)).2
  nlinarith [sq_nonneg ‖w‖]

/-- Global nonexpansion is for the literal ambient chord, not arc distance. -/
theorem inverseChart_contraction (hp : ‖p‖ = 1) (u v : (ℝ ∙ p)ᗮ) :
    ‖(stereoInvFun hp u : E) - (stereoInvFun hp v : E)‖ ≤ ‖u - v‖ := by
  have hq : chartFactor u * chartFactor v ≤ 1 := by
    nlinarith [chartFactor_pos u, chartFactor_pos v,
      chartFactor_le_one p u, chartFactor_le_one p v]
  have hm := mul_le_mul_of_nonneg_right hq (sq_nonneg ‖u - v‖)
  rw [← inverseChart_chord_sq p hp u v] at hm
  nlinarith [norm_nonneg ((stereoInvFun hp u : E) - (stereoInvFun hp v : E)),
    norm_nonneg (u - v)]

/-- Quantitative bounded inverse estimate, without a separate inverse oracle. -/
theorem inverseChart_lower_on_ball (hp : ‖p‖ = 1) (M : ℝ) (hM : 0 ≤ M)
    (u v : (ℝ ∙ p)ᗮ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    (4 / (M ^ 2 + 4)) * ‖u - v‖ ≤
      ‖(stereoInvFun hp u : E) - (stereoInvFun hp v : E)‖ := by
  have huq : 4 / (M ^ 2 + 4) ≤ chartFactor u := by
    unfold chartFactor
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [norm_nonneg u]
  have hvq : 4 / (M ^ 2 + 4) ≤ chartFactor v := by
    unfold chartFactor
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [norm_nonneg v]
  have hc : 0 ≤ (4 / (M ^ 2 + 4) : ℝ) := by positivity
  have hprod : (4 / (M ^ 2 + 4)) ^ 2 ≤ chartFactor u * chartFactor v := by
    simpa only [pow_two] using mul_le_mul huq hvq hc (chartFactor_pos u).le
  have hm := mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖u - v‖)
  rw [← inverseChart_chord_sq p hp u v] at hm
  nlinarith [norm_nonneg ((stereoInvFun hp u : E) - (stereoInvFun hp v : E)),
    mul_nonneg hc (norm_nonneg (u - v))]

/-- Actual positive-radius chart into the ambient vector space. -/
def scaledInverseChart (hp : ‖p‖ = 1) (R : ℝ) (w : (ℝ ∙ p)ᗮ) : E :=
  R • (stereoInvFun hp (R⁻¹ • w) : E)

/-- The scalar `4 R² / (‖w‖² + 4 R²)`, the stereographic conformal factor rescaled to the sphere
of radius `R`. -/
def scaledFactor (R : ℝ) (w : (ℝ ∙ p)ᗮ) : ℝ :=
  4 * R ^ 2 / (‖w‖ ^ 2 + 4 * R ^ 2)

theorem chartFactor_scaled (R : ℝ) (hR : 0 < R) (w : (ℝ ∙ p)ᗮ) :
    chartFactor (R⁻¹ • w) = scaledFactor p R w := by
  have hd : ‖w‖ ^ 2 + 4 * R ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hi : (R⁻¹ * ‖w‖) ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  simp only [chartFactor, scaledFactor, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  field_simp [hR.ne', hd, hi]

theorem norm_scaledInverseChart (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (w : (ℝ ∙ p)ᗮ) : ‖scaledInverseChart p hp R w‖ = R := by
  simp only [scaledInverseChart, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hn : ‖(stereoInvFun hp (R⁻¹ • w) : E)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (stereoInvFun hp (R⁻¹ • w)).property
  rw [hn, mul_one]

theorem scaledInverseChart_chord_sq (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (u v : (ℝ ∙ p)ᗮ) :
    ‖scaledInverseChart p hp R u - scaledInverseChart p hp R v‖ ^ 2 =
      scaledFactor p R u * scaledFactor p R v * ‖u - v‖ ^ 2 := by
  simp only [scaledInverseChart, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hR, mul_pow]
  rw [inverseChart_chord_sq p hp, chartFactor_scaled p R hR,
    chartFactor_scaled p R hR]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  field_simp [hR.ne']

theorem scaledInverseChart_contraction (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (u v : (ℝ ∙ p)ᗮ) :
    ‖scaledInverseChart p hp R u - scaledInverseChart p hp R v‖ ≤ ‖u - v‖ := by
  calc
    _ = R * ‖(stereoInvFun hp (R⁻¹ • u) : E) -
        (stereoInvFun hp (R⁻¹ • v) : E)‖ := by
      rw [scaledInverseChart, scaledInverseChart, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ R * ‖R⁻¹ • u - R⁻¹ • v‖ :=
      mul_le_mul_of_nonneg_left (inverseChart_contraction p hp _ _) hR.le
    _ = ‖u - v‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

theorem scaledInverseChart_lower_on_ball (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (M : ℝ) (hM : 0 ≤ M) (u v : (ℝ ∙ p)ᗮ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    (4 * R ^ 2 / (M ^ 2 + 4 * R ^ 2)) * ‖u - v‖ ≤
      ‖scaledInverseChart p hp R u - scaledInverseChart p hp R v‖ := by
  have huq : 4 * R ^ 2 / (M ^ 2 + 4 * R ^ 2) ≤ scaledFactor p R u := by
    unfold scaledFactor
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [norm_nonneg u]
  have hvq : 4 * R ^ 2 / (M ^ 2 + 4 * R ^ 2) ≤ scaledFactor p R v := by
    unfold scaledFactor
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [norm_nonneg v]
  have hc : 0 ≤ (4 * R ^ 2 / (M ^ 2 + 4 * R ^ 2) : ℝ) := by positivity
  have hqu : 0 ≤ scaledFactor p R u := by unfold scaledFactor; positivity
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul huq hvq hc hqu) (sq_nonneg ‖u - v‖)
  rw [← scaledInverseChart_chord_sq p hp R hR u v] at hm
  nlinarith [norm_nonneg (scaledInverseChart p hp R u - scaledInverseChart p hp R v),
    mul_nonneg hc (norm_nonneg (u - v))]

/-- Literal pole-coordinate formula; its threshold gives the lower cap. -/
theorem inner_scaledInverseChart (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (w : (ℝ ∙ p)ᗮ) :
    inner ℝ p (scaledInverseChart p hp R w) =
      R * (‖w‖ ^ 2 - 4 * R ^ 2) / (‖w‖ ^ 2 + 4 * R ^ 2) := by
  have hd : ‖w‖ ^ 2 + 4 * R ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hi : (R⁻¹ * ‖w‖) ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hpw : inner ℝ p (w : E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  simp only [scaledInverseChart, stereoInvFun, stereoInvFunAux,
    real_inner_smul_right, inner_add_right, Submodule.coe_smul_of_tower,
    hpw, mul_zero, zero_add, real_inner_self_eq_norm_sq, hp, one_pow,
    mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  simp only [← Submodule.norm_coe]
  field_simp [hR.ne', hd, hi]

/-- Exact cap/ball preimage condition, including s=0. -/
theorem scaledInverseChart_cap_iff (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (s : ℝ) (hs : 0 ≤ s) (w : (ℝ ∙ p)ᗮ) :
    inner ℝ p (scaledInverseChart p hp R w) ≤
      R * (s ^ 2 - 4 * R ^ 2) / (s ^ 2 + 4 * R ^ 2) ↔ ‖w‖ ≤ s := by
  rw [inner_scaledInverseChart p hp R hR]
  rw [div_le_div_iff₀ (by positivity : 0 < ‖w‖ ^ 2 + 4 * R ^ 2)
    (by positivity : 0 < s ^ 2 + 4 * R ^ 2)]
  constructor
  · intro h
    by_contra hh
    have hsq : s ^ 2 < ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have ht : 0 < 8 * R ^ 3 * (‖w‖ ^ 2 - s ^ 2) :=
      mul_pos (by positivity) (sub_pos.mpr hsq)
    nlinarith
  · intro h
    have hsq : ‖w‖ ^ 2 ≤ s ^ 2 := by nlinarith [norm_nonneg w]
    have ht : 0 ≤ 8 * R ^ 3 * (s ^ 2 - ‖w‖ ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
    nlinarith

/-- A finite-radius lower-cap threshold always excludes the north pole. -/
theorem lower_cap_threshold_lt (R : ℝ) (hR : 0 < R) (s : ℝ) :
    R * (s ^ 2 - 4 * R ^ 2) / (s ^ 2 + 4 * R ^ 2) < R := by
  apply (div_lt_iff₀ (by positivity : 0 < s ^ 2 + 4 * R ^ 2)).2
  have ht : 0 < R ^ 3 := pow_pos hR 3
  nlinarith

end NumStability.Geometry.Sphere.Stereographic


namespace NumStability.Geometry.Sphere.Stereographic
open Metric Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (p : E)

/-- Full ambient-set cap image: no measurable-event restriction or missing
north-pole outcome is hidden. Finite s excludes the pole by a proved bound. -/
theorem scaledInverseChart_image_closedBall (hp : ‖p‖ = 1)
    (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 0 ≤ s) :
    scaledInverseChart p hp R '' closedBall (0 : (ℝ ∙ p)ᗮ) s =
      {x : E | ‖x‖ = R ∧ inner ℝ p x ≤
        R * (s ^ 2 - 4 * R ^ 2) / (s ^ 2 + 4 * R ^ 2)} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨norm_scaledInverseChart p hp R hR w, ?_⟩
    apply (scaledInverseChart_cap_iff p hp R hR s hs w).2
    rw [mem_closedBall] at hw
    change dist (w : E) (0 : E) ≤ s at hw
    change ‖(w : E)‖ ≤ s
    rwa [dist_zero_right] at hw
  · rintro ⟨hx, hcap⟩
    let y : sphere (0 : E) 1 := ⟨R⁻¹ • x, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), hx, inv_mul_cancel₀ hR.ne']⟩
    have hyx : R • (y : E) = x := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    have hyn : (y : E) ≠ p := by
      intro he
      have hxp : x = R • p := by rw [← hyx, he]
      have hip : inner ℝ p x = R := by
        rw [hxp, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
        ring
      rw [hip] at hcap
      exact (not_le_of_gt (lower_cap_threshold_lt R hR s)) hcap
    let w : (ℝ ∙ p)ᗮ := R • stereoToFun p (y : E)
    have hmap : scaledInverseChart p hp R w = x := by
      dsimp only [scaledInverseChart, w]
      rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, stereo_left_inv hp hyn]
      exact hyx
    refine ⟨w, ?_, hmap⟩
    rw [mem_closedBall]
    change dist (w : E) (0 : E) ≤ s
    rw [dist_zero_right]
    change ‖w‖ ≤ s
    apply (scaledInverseChart_cap_iff p hp R hR s hs w).1
    rwa [hmap]

/-- The exact center endpoint is the south pole at every scale. -/
theorem scaledInverseChart_zero (hp : ‖p‖ = 1) (R : ℝ) :
    scaledInverseChart p hp R (0 : (ℝ ∙ p)ᗮ) = (-R) • p := by
  simp only [scaledInverseChart, smul_zero, stereoInvFun, stereoInvFunAux,
    Submodule.coe_zero, norm_zero]
  norm_num
  module

end NumStability.Geometry.Sphere.Stereographic
