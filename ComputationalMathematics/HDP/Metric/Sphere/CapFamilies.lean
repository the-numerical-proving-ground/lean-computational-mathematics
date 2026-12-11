import ComputationalMathematics.HDP.Metric.Sphere.CapComparison
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Metric caps and linear sublevels on Euclidean spheres

On every positive-radius sphere in positive dimension, closed metric caps with
arbitrary real radii are exactly the sublevel sets of real linear functionals.
The coefficient and threshold are unrestricted, including zero coefficients.
Negative radii give empty caps, radius zero gives a singleton, and radii at least
the diameter give the whole sphere. The converse uses an actual normalized
antipodal coefficient center, with a guarded square-root radius formula.
-/
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace NumStability.HDP.Metric.Sphere.CapFamilies
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.CapComparison

/-- The exact squared chord-distance formula at arbitrary radius. -/
lemma radius_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (x a : RadiusSphere E R) :
    dist x a ^ 2 = 2 * R ^ 2 - 2 * inner ℝ x.val a.val := by
  change dist x.val a.val ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, x.property, a.property]
  ring

/-- The actual sphere has a point in every positive dimension and radius. -/
private def coordinateCenter (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R) : RadiusSphere (Euclidean n) R :=
  ⟨R • EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    simp⟩

/-- Every sphere chord is at most its diameter2R, including the two-point case. -/
private lemma sphere_dist_le_diameter {n : ℕ} {R : ℝ} (x a : RadiusSphere (Euclidean n) R) : dist x a ≤ 2 * R := by
  change ‖x.val - a.val‖ ≤ 2 * R
  calc
    _ ≤ ‖x.val‖ + ‖a.val‖ := norm_sub_le _ _
    _ = 2 * R := by rw [x.property, a.property]; ring

private lemma metric_cap_negative {n : ℕ} {R r : ℝ} (a : RadiusSphere (Euclidean n) R) (hr : r < 0) :
    Metric.closedBall a r = (∅ : Set (RadiusSphere (Euclidean n) R)) := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact not_le_of_gt hr (dist_nonneg.trans hx)

private lemma metric_cap_zero {n : ℕ} {R : ℝ} (a : RadiusSphere (Euclidean n) R) :
    Metric.closedBall a 0 = ({a} : Set (RadiusSphere (Euclidean n) R)) := by
  ext x
  simp

lemma metric_cap_full {n : ℕ} {R r : ℝ} (a : RadiusSphere (Euclidean n) R) (hr : 2 * R ≤ r) :
    Metric.closedBall a r = (Set.univ : Set (RadiusSphere (Euclidean n) R)) := by
  exact Set.eq_univ_of_forall (fun x => (sphere_dist_le_diameter x a).trans hr)

/-- Exact nonnegative-radius cap formula; squaring is used only with its valid
nonnegative distance/radius guards. -/
lemma metric_cap_nonnegative_formula {n : ℕ} {R r : ℝ} (a : RadiusSphere (Euclidean n) R) (hr : 0 ≤ r) :
    Metric.closedBall a r = lowerCap n R (-a.val) (r ^ 2 / 2 - R ^ 2) := by
  ext x
  change dist x a ≤ r ↔ inner ℝ (-a.val) x.val ≤ r ^ 2 / 2 - R ^ 2
  rw [inner_neg_left]
  have hs := radius_dist_sq x a
  have hc := real_inner_comm a.val x.val
  constructor
  · intro h
    have hsq := (sq_le_sq₀ dist_nonneg hr).mpr h
    nlinarith
  · intro h
    apply (sq_le_sq₀ dist_nonneg hr).mp
    nlinarith

/-- Every closed metric cap with ANY real radius is a linear sublevel, with
no nonzero-coefficient condition. -/
theorem metric_cap_is_linear_sublevel {n : ℕ} {R : ℝ} (a : RadiusSphere (Euclidean n) R) (r : ℝ) :
    ∃ p : Euclidean n, ∃ b : ℝ, Metric.closedBall a r = lowerCap n R p b := by
  by_cases hr : 0 ≤ r
  · exact ⟨-a.val, r ^ 2 / 2 - R ^ 2, metric_cap_nonnegative_formula a hr⟩
  · refine ⟨0, -1, ?_⟩
    rw [metric_cap_negative a (lt_of_not_ge hr)]
    ext x
    simp [lowerCap]

/-- Literal centered antipodal point for a nonzero coefficient. -/
def coefficientCenter {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Euclidean n) (hp : p ≠ 0) : RadiusSphere (Euclidean n) R :=
  ⟨-((R / ‖p‖) • p), by
    rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR (norm_pos_iff.mpr hp))]
    exact div_mul_cancel₀ R (norm_ne_zero_iff.mpr hp)⟩

/-- Squared chord distance from the actual antipodal coefficient center. -/
lemma dist_coefficientCenter_sq {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Euclidean n) (hp : p ≠ 0) (x : RadiusSphere (Euclidean n) R) :
    dist x (coefficientCenter hR p hp) ^ 2 =
      2 * R ^ 2 + (2 * R / ‖p‖) * inner ℝ p x.val := by
  rw [radius_dist_sq]
  change 2 * R ^ 2 - 2 * inner ℝ x.val (-((R / ‖p‖) • p)) = _
  rw [inner_neg_right, real_inner_smul_right, real_inner_comm x.val p]
  ring

/-- Exact square-root radius representation, retaining its radius0 boundary. -/
lemma linear_sublevel_nonnegative_square_formula {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Euclidean n) (hp : p ≠ 0) (b : ℝ)
    (hq : 0 ≤ 2 * R ^ 2 + 2 * R * b / ‖p‖) :
    lowerCap n R p b = Metric.closedBall (coefficientCenter hR p hp)
      (Real.sqrt (2 * R ^ 2 + 2 * R * b / ‖p‖)) := by
  have hcoef : 0 < 2 * R / ‖p‖ := div_pos (mul_pos (by norm_num) hR) (norm_pos_iff.mpr hp)
  have hqEq : 2 * R ^ 2 + 2 * R * b / ‖p‖ =
      2 * R ^ 2 + (2 * R / ‖p‖) * b := by ring
  ext x
  change inner ℝ p x.val ≤ b ↔
    dist x (coefficientCenter hR p hp) ≤ Real.sqrt (2 * R ^ 2 + 2 * R * b / ‖p‖)
  have hd := dist_coefficientCenter_sq hR p hp x
  constructor
  · intro h
    apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hq, hd, hqEq]
    have hm := mul_le_mul_of_nonneg_left h hcoef.le
    linarith
  · intro h
    have hs := (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mpr h
    rw [Real.sq_sqrt hq, hd, hqEq] at hs
    exact le_of_mul_le_mul_left ((add_le_add_iff_left (2 * R ^ 2)).mp hs) hcoef

/-- A negative candidate squared radius means the linear sublevel is genuinely
empty, not an invalid square-root0 singleton interpretation. -/
lemma linear_sublevel_negative_square_empty {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Euclidean n) (hp : p ≠ 0) (b : ℝ)
    (hq : 2 * R ^ 2 + 2 * R * b / ‖p‖ < 0) : lowerCap n R p b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hbound := abs_real_inner_le_norm p x.val
  rw [x.property] at hbound
  have hlow : -(‖p‖ * R) ≤ b := (abs_le.mp hbound).1.trans hx
  have hs : (2 * R ^ 2 + 2 * R * b / ‖p‖) * ‖p‖ =
      2 * R ^ 2 * ‖p‖ + 2 * R * b := by
    field_simp [norm_ne_zero_iff.mpr hp]
  have hneg := mul_neg_of_neg_of_pos hq (norm_pos_iff.mpr hp)
  have hnonneg := mul_nonneg (show 0 ≤ 2 * R by positivity) (show 0 ≤ b + ‖p‖ * R by linarith)
  nlinarith

/-- The true minimum-height cap is the radius-zero singleton, for a nonzero
coefficient; it is not the empty cap at negative metric radius. -/
lemma linear_sublevel_minimum_singleton {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : Euclidean n) (hp : p ≠ 0) :
    lowerCap n R p (-R * ‖p‖) = {coefficientCenter hR p hp} := by
  have hq : 2 * R ^ 2 + 2 * R * (-R * ‖p‖) / ‖p‖ = 0 := by
    field_simp [norm_ne_zero_iff.mpr hp]
    ring
  rw [linear_sublevel_nonnegative_square_formula hR p hp (-R * ‖p‖) (by rw [hq]),
    hq, Real.sqrt_zero, metric_cap_zero]

/-- The maximum-height sublevel is the whole sphere, including a zero coefficient. -/
lemma linear_sublevel_maximum_full {n : ℕ} {R : ℝ} (p : Euclidean n) :
    lowerCap n R p (R * ‖p‖) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have h := abs_real_inner_le_norm p x.val
  rw [x.property] at h
  change inner ℝ p x.val ≤ R * ‖p‖
  simpa only [mul_comm] using (le_abs_self (inner ℝ p x.val)).trans h

/-- Every unrestricted linear sublevel is one actual metric cap with a real
radius. Zero coefficients are kept and use a genuine coordinate center. -/
theorem linear_sublevel_is_metric_cap (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R)
    (p : Euclidean n) (b : ℝ) :
    ∃ a : RadiusSphere (Euclidean n) R, ∃ r : ℝ, lowerCap n R p b = Metric.closedBall a r := by
  by_cases hp : p = 0
  · subst p
    let a := coordinateCenter n hn R hR
    by_cases hb : 0 ≤ b
    · refine ⟨a, 2 * R, ?_⟩
      rw [metric_cap_full a le_rfl]
      ext x
      simp [lowerCap, hb]
    · refine ⟨a, -1, ?_⟩
      rw [metric_cap_negative a (by norm_num)]
      ext x
      simp [lowerCap, hb]
  · by_cases hq : 0 ≤ 2 * R ^ 2 + 2 * R * b / ‖p‖
    · exact ⟨coefficientCenter hR p hp, Real.sqrt (2 * R ^ 2 + 2 * R * b / ‖p‖),
        linear_sublevel_nonnegative_square_formula hR p hp b hq⟩
    · refine ⟨coefficientCenter hR p hp, -1, ?_⟩
      rw [linear_sublevel_negative_square_empty hR p hp b (lt_of_not_ge hq),
        metric_cap_negative _ (by norm_num)]

/-- The COMPLETE two families coincide when metric radius and linear data range
unrestrictedly; this is a mathematical equality, not a source naming choice. -/
theorem complete_cap_families_equal (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 < R) :
    {A : Set (RadiusSphere (Euclidean n) R) | ∃ a : RadiusSphere (Euclidean n) R, ∃ r : ℝ, A = Metric.closedBall a r} =
      {A : Set (RadiusSphere (Euclidean n) R) | ∃ p : Euclidean n, ∃ b : ℝ, A = lowerCap n R p b} := by
  ext A
  constructor
  · rintro ⟨a, r, rfl⟩
    obtain ⟨p, b, h⟩ := metric_cap_is_linear_sublevel a r
    exact ⟨p, b, h⟩
  · rintro ⟨p, b, rfl⟩
    obtain ⟨a, r, h⟩ := linear_sublevel_is_metric_cap n hn R hR p b
    exact ⟨a, r, h⟩

end NumStability.HDP.Metric.Sphere.CapFamilies
