import ComputationalMathematics.HDP.Metric.Sphere.Defs
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Angular distance on round spheres

Radius times the central angle agrees with the shorter great-circle arc on
connected Euclidean round spheres. The angular formula also defines a two-point
extension on S0; no shortest arc between its distinct points is asserted.
-/
noncomputable section
namespace NumStability.HDP.Metric.Sphere.Geodesic
open NumStability.HDP.Metric.Sphere
open InnerProductGeometry
open scoped InnerProductSpace

/-- Radius times the central angle; on connected Euclidean round spheres this
is the shorter great-circle arc distance. The n=1 path-metric issue is separate. -/
def angularDistance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (x y : RadiusSphere E R) : ℝ := R * angle x.val y.val

/-- The arc/chord distortion is universal and independent of dimension and radius. -/
theorem angularDistance_le_pi_half_dist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x y : RadiusSphere E R) :
    angularDistance R x y ≤ (Real.pi / 2) * dist x y := by
  let θ := angle x.val y.val
  have hθ0 : 0 ≤ θ := angle_nonneg _ _
  have hθπ : θ ≤ Real.pi := angle_le_pi _ _
  have hs0 : 0 ≤ Real.sin (θ/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hsin : θ / Real.pi ≤ Real.sin (θ/2) := by
    have h := Real.mul_le_sin (x := θ/2) (by positivity) (by linarith)
    (convert h using 1; ring)
  have hd : dist x y ^ 2 = 2 * R^2 * (1 - Real.cos θ) := by
    change dist x.val y.val ^ 2 = _
    rw [dist_eq_norm,norm_sub_pow_two_real]
    have hi := cos_angle_mul_norm_mul_norm x.val y.val
    rw [x.property,y.property] at hi ⊢
    dsimp [θ]
    nlinarith [hi]
  have hsquare : (Real.sin (θ/2))^2 = (dist x y / (2*R))^2 := by
    rw [Real.sin_sq_eq_half_sub,div_pow,hd]
    field_simp
  have hsle : Real.sin (θ/2) ≤ dist x y / (2*R) := by
    have hnonneg : 0 ≤ dist x y / (2*R) := div_nonneg dist_nonneg (by positivity)
    nlinarith
  have hratio := hsin.trans hsle
  have h := (div_le_div_iff₀ Real.pi_pos (by positivity : 0 < 2*R)).mp hratio
  dsimp [angularDistance]
  change R * θ ≤ _
  nlinarith
/-- The admissible Lipschitz constants of `f` for the angular distance on the sphere of
radius `R`. -/
def angularLipschitzConstants {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (f : RadiusSphere E R → ℝ) : Set ℝ :=
  {L | ∀ x y, dist (f x) (f y) ≤ L * angularDistance R x y}

theorem angularDistance_pos_of_ne
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {x y : RadiusSphere E R} (hxy : x ≠ y) :
    0 < angularDistance R x y := by
  apply mul_pos hR
  by_contra h
  have hz : angle x.val y.val = 0 :=
    le_antisymm (le_of_not_gt h) (angle_nonneg _ _)
  exact hxy (Subtype.ext (eq_of_angle_eq_zero_of_norm_eq hz (x.property.trans y.property.symm)))

theorem angularLipschitzConstants_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) [Nontrivial (RadiusSphere E R)]
    {f : RadiusSphere E R → ℝ} {L : ℝ} (hL : L ∈ angularLipschitzConstants f) : 0 ≤ L := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (RadiusSphere E R)
  have hp := angularDistance_pos_of_ne hR hxy
  have hb := hL x y
  by_contra h
  have hn := mul_neg_of_neg_of_pos (lt_of_not_ge h) hp
  have hd : 0 ≤ dist (f x) (f y) := dist_nonneg
  linarith


end NumStability.HDP.Metric.Sphere.Geodesic
