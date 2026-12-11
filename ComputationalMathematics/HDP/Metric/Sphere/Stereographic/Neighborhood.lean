import ComputationalMathematics.HDP.Metric.Sphere.Stereographic.Area
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Witnessed sphere neighborhoods under scaled charts

The actual radius-sphere metric and explicit inverse chart control every neighborhood witness. Quantitative escape bounds exclude the pole and compare coordinate and spherical neighborhoods without a metric or law callback.
-/

noncomputable section

namespace NumStability.HDP.Metric.Sphere.Stereographic
open _root_.Metric Set NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open scoped InnerProductSpace Pointwise
open NumStability.Geometry.Sphere.Stereographic NumStability.HDP.Metric.Sphere.Stereographic

variable {n : ℕ} (p : EuclideanSpace ℝ (Fin n))

/-- The point `R • p` of the sphere of radius `R`, for a unit vector `p`. -/
def northPoint (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R) :
    RadiusSphere (EuclideanSpace ℝ (Fin n)) R :=
  ⟨R • p, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hp, mul_one]⟩

theorem dist_scaledSphereChart (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (u v : (ℝ ∙ p)ᗮ) :
    dist (scaledSphereChart p hp R hR u) (scaledSphereChart p hp R hR v) =
      ‖scaledInverseChart p hp R u - scaledInverseChart p hp R v‖ := by
  change dist (scaledInverseChart p hp R u) (scaledInverseChart p hp R v) = _
  rw [dist_eq_norm]

/-- Every outcome except the actual north pole has actual inverse coordinates. -/
theorem exists_inverse_of_ne_north (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (x : RadiusSphere (EuclideanSpace ℝ (Fin n)) R)
    (hx : x ≠ northPoint p hp R hR) :
    ∃ z : (ℝ ∙ p)ᗮ, scaledSphereChart p hp R hR z = x := by
  let g := (metricToNormSphere n).trans (radiusScale R hR)
  let y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := g.symm x
  have hyx : g y = x := g.apply_symm_apply x
  have hyn : (y : EuclideanSpace ℝ (Fin n)) ≠ p := by
    intro he
    apply hx
    apply Subtype.ext
    rw [← hyx]
    change R • (y : EuclideanSpace ℝ (Fin n)) = R • p
    rw [he]
  refine ⟨R • stereoToFun p (y : EuclideanSpace ℝ (Fin n)), ?_⟩
  change g (stereoInvFun hp (R⁻¹ • (R • stereoToFun p (y : EuclideanSpace ℝ (Fin n))))) = x
  rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, stereo_left_inv hp hyn]
  exact hyx

/-- The actual pole separation is 2R in the public ambient chord metric. -/
theorem north_south_distance (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R) :
    dist (northPoint p hp R hR) (scaledSphereChart p hp R hR 0) = 2 * R := by
  change ‖R • p - scaledInverseChart p hp R 0‖ = _
  rw [scaledInverseChart_zero p hp R]
  have he : R • p - (-R) • p = (2 * R) • p := by module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp, mul_one]

/-- Exact south-pole chord identity, used to derive inverse escape. -/
theorem south_chord_sq (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (z : (ℝ ∙ p)ᗮ) :
    dist (scaledSphereChart p hp R hR z) (scaledSphereChart p hp R hR 0) ^ 2 =
      4 * R ^ 2 * ‖z‖ ^ 2 / (‖z‖ ^ 2 + 4 * R ^ 2) := by
  rw [dist_scaledSphereChart, scaledInverseChart_chord_sq p hp R hR]
  simp only [scaledFactor, norm_zero, zero_pow two_ne_zero, zero_add, sub_zero]
  field_simp [hR.ne', ne_of_gt (show 0 < ‖z‖ ^ 2 + 4 * R ^ 2 by positivity)]

/-- The uniform bound is derived from the exact actual chord formula. -/
theorem inverse_norm_le_two_of_south_chord_le (hp : ‖p‖ = 1)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 ≤ L) (hLR : L ≤ R)
    (z : (ℝ ∙ p)ᗮ)
    (hz : dist (scaledSphereChart p hp R hR z) (scaledSphereChart p hp R hR 0) ≤ L) :
    ‖z‖ ≤ 2 * L := by
  let D := dist (scaledSphereChart p hp R hR z) (scaledSphereChart p hp R hR 0)
  have hD : 0 ≤ D := dist_nonneg
  have hDs : D ^ 2 ≤ L ^ 2 := by dsimp only [D]; nlinarith
  have hRs : L ^ 2 ≤ R ^ 2 := by nlinarith
  have he : D ^ 2 * (‖z‖ ^ 2 + 4 * R ^ 2) = 4 * R ^ 2 * ‖z‖ ^ 2 := by
    exact (eq_div_iff (ne_of_gt (by positivity))).mp (south_chord_sq p hp R hR z)
  have hm := mul_le_mul_of_nonneg_right hDs
    (show 0 ≤ ‖z‖ ^ 2 + 4 * R ^ 2 by positivity)
  have hrm := mul_le_mul_of_nonneg_right hRs (sq_nonneg ‖z‖)
  have hkey : 3 * R ^ 2 * ‖z‖ ^ 2 ≤ 4 * R ^ 2 * L ^ 2 := by nlinarith
  by_contra hn
  have hzn : 4 * L ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hpos : 0 < R ^ 2 * (‖z‖ ^ 2 - 4 * L ^ 2) :=
    mul_pos (sq_pos_of_pos hR) (sub_pos.mpr hzn)
  nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg ‖z‖)]

/-- A nearby actual set witness bounds distance to the actual south pole. -/
theorem nearby_south_distance_le (hp : ‖p‖ = 1) (R : ℝ) (hR : 0 < R)
    (M t : ℝ) (w : (ℝ ∙ p)ᗮ) (hw : ‖w‖ ≤ M)
    (x : RadiusSphere (EuclideanSpace ℝ (Fin n)) R)
    (hx : dist x (scaledSphereChart p hp R hR w) ≤ t) :
    dist x (scaledSphereChart p hp R hR 0) ≤ M + t := by
  have hw0 : dist (scaledSphereChart p hp R hR w) (scaledSphereChart p hp R hR 0) ≤ M := by
    rw [dist_scaledSphereChart]
    exact (scaledInverseChart_contraction p hp R hR w 0).trans (by simpa using hw)
  calc
    _ ≤ dist x (scaledSphereChart p hp R hR w) +
        dist (scaledSphereChart p hp R hR w) (scaledSphereChart p hp R hR 0) := dist_triangle _ _ _
    _ ≤ t + M := add_le_add hx hw0
    _ = _ := add_comm _ _

/-- Explicit finite-radius transfer; all inverse points and set witnesses
are actual and no minimizer or inverse-bound hypothesis is supplied. -/
theorem neighborhood_transfer_of_radius_bounds (hp : ‖p‖ = 1)
    (M : ℝ) (hM : 0 ≤ M) (t : ℝ) (ht : 0 < t) (η : ℝ) (_hη : 0 < η)
    (R : ℝ) (hR : 0 < R) (hlarge : M + t < R)
    (hsmall : t * (M + t) ^ 2 / R ^ 2 ≤ η)
    (K : Set (ℝ ∙ p)ᗮ) (hK : ∀ w ∈ K, ‖w‖ ≤ M) :
    closedRadiusNeighborhood (scaledSphereChart p hp R hR '' K) t ⊆
      scaledSphereChart p hp R hR '' closedRadiusNeighborhood K (t + η) := by
  intro x hx
  rcases hx with ⟨y, ⟨w, hw, rfl⟩, hxy⟩
  have hxS := nearby_south_distance_le p hp R hR M t w (hK w hw) x hxy
  have hxN : x ≠ northPoint p hp R hR := by
    intro he
    rw [he, north_south_distance p hp R hR] at hxS
    linarith
  obtain ⟨z, hz⟩ := exists_inverse_of_ne_north p hp R hR x hxN
  have hL : 0 ≤ M + t := by linarith
  have hzB : ‖z‖ ≤ 2 * (M + t) := by
    apply inverse_norm_le_two_of_south_chord_le p hp R hR (M + t) hL hlarge.le z
    rwa [hz]
  have hwB : ‖w‖ ≤ 2 * (M + t) := (hK w hw).trans (by linarith)
  have hlow := scaledInverseChart_lower_on_ball p hp R hR
    (2 * (M + t)) (by linarith) z w hzB hwB
  have hdist : ‖scaledInverseChart p hp R z - scaledInverseChart p hp R w‖ ≤ t := by
    rw [← dist_scaledSphereChart p hp R hR, hz]
    exact hxy
  have hq : 4 * R ^ 2 / ((2 * (M + t)) ^ 2 + 4 * R ^ 2) =
      R ^ 2 / (R ^ 2 + (M + t) ^ 2) := by
    field_simp [ne_of_gt (show 0 < R ^ 2 + (M + t) ^ 2 by positivity)]
    ring
  rw [hq] at hlow
  have hlow' := hlow.trans hdist
  have hden : 0 < R ^ 2 + (M + t) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hlow' hden.le
  have hcancel : (R ^ 2 / (R ^ 2 + (M + t) ^ 2) * ‖z - w‖) *
      (R ^ 2 + (M + t) ^ 2) = R ^ 2 * ‖z - w‖ := by
    field_simp [hden.ne']
  rw [hcancel] at hmul
  have hsmall' : t * (M + t) ^ 2 ≤ η * R ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hR)).mp hsmall
  have hzw : ‖z - w‖ ≤ t + η := by
    by_contra hh
    have hpz : 0 < R ^ 2 * (‖z - w‖ - (t + η)) :=
      mul_pos (sq_pos_of_pos hR) (sub_pos.mpr (lt_of_not_ge hh))
    nlinarith
  refine ⟨z, ?_, hz⟩
  refine ⟨w, hw, ?_⟩
  change dist (z : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) ≤ t + η
  rw [dist_eq_norm]
  exact hzw

/-- Elementary growth provides the radius threshold; no desired geometric
inclusion is a premise of this existence statement. -/
theorem exists_large_radius_bounds (M : ℝ) (hM : 0 ≤ M)
    (t : ℝ) (ht : 0 < t) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      0 < R ∧ M + t < R ∧ t * (M + t) ^ 2 / R ^ 2 ≤ η := by
  let X := t * (M + t) ^ 2 / η
  let R₀ := M + t + Real.sqrt X + 1
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hsq := Real.sq_sqrt hX
  have hs := Real.sqrt_nonneg X
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; linarith
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR
  have hRp : 0 < R := hR₀.trans_le hR
  have hL : M + t < R := by dsimp only [R₀] at hR; linarith
  have hsqrt : Real.sqrt X ≤ R := by dsimp only [R₀] at hR; linarith
  have hR2 : X ≤ R ^ 2 := by nlinarith
  have hb : t * (M + t) ^ 2 ≤ R ^ 2 * η := (div_le_iff₀ hη).mp hR2
  exact ⟨hRp, hL, (div_le_iff₀ (sq_pos_of_pos hRp)).mpr (by nlinarith)⟩

/-- Uniform large-radius inclusion for every bounded coordinate set and its
actual witnessed neighborhoods. -/
theorem eventual_neighborhood_transfer (hp : ‖p‖ = 1)
    (M : ℝ) (hM : 0 ≤ M) (t : ℝ) (ht : 0 < t) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (R : ℝ) (hR : 0 < R), R₀ ≤ R →
      ∀ K : Set (ℝ ∙ p)ᗮ, (∀ w ∈ K, ‖w‖ ≤ M) →
        closedRadiusNeighborhood (scaledSphereChart p hp R hR '' K) t ⊆
          scaledSphereChart p hp R hR '' closedRadiusNeighborhood K (t + η) := by
  obtain ⟨R₀, hR₀, hbound⟩ := exists_large_radius_bounds M hM t ht η hη
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR hlarge K hK
  have hb := hbound R hlarge
  exact neighborhood_transfer_of_radius_bounds p hp M hM t ht η hη R hR hb.2.1 hb.2.2 K hK

set_option backward.isDefEq.respectTransparency false in
/-- Left comparison inclusion uses the existing exact Minkowski sum of
closed balls and the checked global contraction, with original witnesses. -/
theorem image_closedBall_add_subset_neighborhood (hp : ‖p‖ = 1)
    (R : ℝ) (hR : 0 < R) (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
    scaledSphereChart p hp R hR '' closedBall (0 : (ℝ ∙ p)ᗮ) (s + t) ⊆
      closedRadiusNeighborhood
        (scaledSphereChart p hp R hR '' closedBall (0 : (ℝ ∙ p)ᗮ) s) t := by
  rintro x ⟨z, hz, rfl⟩
  have hz' : z ∈ closedBall (0 : (ℝ ∙ p)ᗮ) s + closedBall (0 : (ℝ ∙ p)ᗮ) t := by
    have hballs : closedBall (0 : (ℝ ∙ p)ᗮ) s + closedBall (0 : (ℝ ∙ p)ᗮ) t =
        closedBall (0 : (ℝ ∙ p)ᗮ) (s + t) := by
      simpa only [zero_add] using
        (closedBall_add_closedBall hs ht (0 : (ℝ ∙ p)ᗮ) (0 : (ℝ ∙ p)ᗮ))
    rw [hballs]
    exact hz
  rcases hz' with ⟨u, hu, v, hv, huv⟩
  refine ⟨scaledSphereChart p hp R hR u, ⟨u, hu, rfl⟩, ?_⟩
  rw [dist_scaledSphereChart]
  apply (scaledInverseChart_contraction p hp R hR z u).trans
  have hv' : ‖v‖ ≤ t := by
    rw [mem_closedBall] at hv
    change dist (v : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)) ≤ t at hv
    rwa [dist_zero_right] at hv
  simpa only [← huv, add_sub_cancel_left] using hv'

end NumStability.HDP.Metric.Sphere.Stereographic
