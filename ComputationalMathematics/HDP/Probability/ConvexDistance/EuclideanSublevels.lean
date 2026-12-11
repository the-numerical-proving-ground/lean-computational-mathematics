import ComputationalMathematics.HDP.Probability.ConvexDistance.Geometry
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# From mismatch hulls to Euclidean sublevels

Coordinatewise bounded real vectors transfer mismatch convex distance to Euclidean point-hull and intrinsic convex Lipschitz sublevel estimates.
-/

noncomputable section
open scoped NNReal
namespace NumStability.HDP.Probability.ConvexDistance.Geometry

/-- The coordinate vector `a` as a point of Euclidean space `E n`. -/
def point {n : ℕ} (a : Fin n → ℝ) : E n := WithLp.toLp 2 a

/-- The convex hull in `E n` of the points of the finite set `A`. -/
def pointHull {n : ℕ} (A : Finset (Fin n → ℝ)) : Set (E n) :=
  convexHull ℝ (point '' (↑A : Set (Fin n → ℝ)))

/-- The pair of the mismatch indicator vector of `x` and `a` with the point `a`. -/
def pairedVertex {n : ℕ} (x a : Fin n → ℝ) : E n × E n :=
  (mismatch x a, point a)

/-- The pairs `p` with `|x i - p.2 i| ≤ 2 * p.1 i` for every coordinate `i`. -/
def coordinateTube {n : ℕ} (x : Fin n → ℝ) : Set (E n × E n) :=
  {p | ∀ i, |x i - p.2 i| ≤ 2 * p.1 i}

/-- Product space is used solely for linear/algebraic pairing. Every norm in
    this file is a norm on `E n`, never the ordinary product max norm. -/
theorem coordinateTube_convex {n : ℕ} (x : Fin n → ℝ) :
    Convex ℝ (coordinateTube x) := by
  intro p hp q hq a b ha hb hab i
  have hp' := abs_le.mp (hp i)
  have hq' := abs_le.mp (hq i)
  have hpl := mul_le_mul_of_nonneg_left hp'.1 ha
  have hpu := mul_le_mul_of_nonneg_left hp'.2 ha
  have hql := mul_le_mul_of_nonneg_left hq'.1 hb
  have hqu := mul_le_mul_of_nonneg_left hq'.2 hb
  have hxi : (a + b) * x i = x i := by rw [hab, one_mul]
  change |x i - (a * p.2 i + b * q.2 i)| ≤ 2 * (a * p.1 i + b * q.1 i)
  apply abs_le.mpr
  constructor <;> nlinarith

theorem cube_vertex_in_coordinateTube {n : ℕ} {x a : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (ha : ∀ i, |a i| ≤ 1) :
    pairedVertex x a ∈ coordinateTube x := by
  intro i
  change |x i - a i| ≤ 2 * (if x i = a i then (0 : ℝ) else 1)
  by_cases hi : x i = a i
  · simp [hi]
  · simp only [ite_eq_right hi, mul_one]
    have hxi := abs_le.mp (hx i)
    have hai := abs_le.mp (ha i)
    apply abs_le.mpr
    constructor <;> linarith

theorem coordinateTube_norm_bound {n : ℕ} {x : Fin n → ℝ} {p : E n × E n}
    (hp : p ∈ coordinateTube x) : ‖point x - p.2‖ ≤ 2 * ‖p.1‖ := by
  have hs : ‖point x - p.2‖ ^ 2 ≤ 4 * ‖p.1‖ ^ 2 := by
    rw [norm_sq_sum, norm_sq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    change (x i - p.2 i) ^ 2 ≤ 4 * (p.1 i) ^ 2
    have hb := hp i
    have hpos : 0 ≤ 2 * p.1 i := (abs_nonneg _).trans hb
    have hm := mul_nonneg (sub_nonneg.mpr hb)
      (add_nonneg hpos (abs_nonneg (x i - p.2 i)))
    nlinarith [sq_abs (x i - p.2 i)]
  have hxnonneg := norm_nonneg (point x - p.2)
  have hpnonneg := norm_nonneg p.1
  nlinarith

/-- A single point of the mismatch hull has a matched point in the
    ordinary Euclidean point hull, with the needed factor-two bound. -/
theorem mismatchHull_lift_to_pointHull {n : ℕ} {x : Fin n → ℝ}
    {A : Finset (Fin n → ℝ)} (hx : ∀ i, |x i| ≤ 1)
    (hA : ∀ a ∈ A, ∀ i, |a i| ≤ 1) {v : E n}
    (hv : v ∈ mismatchHull x A) :
    ∃ y ∈ pointHull A, ‖point x - y‖ ≤ 2 * ‖v‖ := by
  let S : Set (E n × E n) := pairedVertex x '' (↑A : Set (Fin n → ℝ))
  let Q : Set (E n × E n) := convexHull ℝ S
  let F : E n × E n →ₗ[ℝ] E n := LinearMap.fst ℝ (E n) (E n)
  let G : E n × E n →ₗ[ℝ] E n := LinearMap.snd ℝ (E n) (E n)
  have hF : F '' Q = mismatchHull x A := by
    change F '' convexHull ℝ S = convexHull ℝ (mismatch x '' (↑A : Set (Fin n → ℝ)))
    rw [F.image_convexHull, Set.image_image]
    rfl
  have hG : G '' Q = pointHull A := by
    change G '' convexHull ℝ S = convexHull ℝ (point '' (↑A : Set (Fin n → ℝ)))
    rw [G.image_convexHull, Set.image_image]
    rfl
  have hQ : Q ⊆ coordinateTube x := by
    apply convexHull_min ?_ (coordinateTube_convex x)
    rintro p ⟨a, ha, rfl⟩
    exact cube_vertex_in_coordinateTube hx (hA a ha)
  rw [← hF] at hv
  obtain ⟨p, hp, hpv⟩ := hv
  change p.1 = v at hpv
  have hy : p.2 ∈ pointHull A := by
    rw [← hG]
    exact ⟨p, hp, rfl⟩
  refine ⟨p.2, hy, ?_⟩
  simpa only [hpv] using coordinateTube_norm_bound (hQ hp)

/-- Euclidean distance to the point hull is at most twice the finite
    mismatch convex distance. The minimizer is in the mismatch hull. -/
theorem exists_pointHull_norm_le_convexDistance {n : ℕ} {x : Fin n → ℝ}
    {A : Finset (Fin n → ℝ)} (hx : ∀ i, |x i| ≤ 1)
    (hA : ∀ a ∈ A, ∀ i, |a i| ≤ 1) (hAne : A.Nonempty) :
    ∃ y ∈ pointHull A, ‖point x - y‖ ≤ 2 * convexDistance x A := by
  obtain ⟨v, hv, hdistv⟩ := (mismatchHull_compact x A).exists_infDist_eq_dist
    (mismatchHull_nonempty x hAne) (0 : E n)
  have hvnorm : ‖v‖ = convexDistance x A := by
    simpa only [convexDistance, dist_zero_left] using hdistv.symm
  obtain ⟨y, hy, hbound⟩ := mismatchHull_lift_to_pointHull hx hA hv
  exact ⟨y, hy, hvnorm ▸ hbound⟩

theorem pointHull_infDist_le_convexDistance {n : ℕ} {x : Fin n → ℝ}
    {A : Finset (Fin n → ℝ)} (hx : ∀ i, |x i| ≤ 1)
    (hA : ∀ a ∈ A, ∀ i, |a i| ≤ 1) (hAne : A.Nonempty) :
    Metric.infDist (point x) (pointHull A) ≤ 2 * convexDistance x A := by
  obtain ⟨y, hy, hbound⟩ := exists_pointHull_norm_le_convexDistance hx hA hAne
  have hdist := Metric.infDist_le_dist_of_mem (x := point x) hy
  exact hdist.trans ((dist_eq_norm (point x) y).symm ▸ hbound)

/-- Convexity and Lipschitz regularity are required only on D. This permits
    later use with an intrinsic cube function extended arbitrarily outside D. -/
theorem convex_lipschitz_sublevel_le_convexDistance {n : ℕ}
    {D : Set (E n)} {f : E n → ℝ} {L : ℝ≥0} {s : ℝ}
    {x : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (hf : ConvexOn ℝ D f) (hLip : LipschitzOnWith L f D)
    (hxD : point x ∈ D) (hAD : ∀ a ∈ A, point a ∈ D)
    (hx : ∀ i, |x i| ≤ 1) (hA : ∀ a ∈ A, ∀ i, |a i| ≤ 1)
    (hAne : A.Nonempty) (hsub : ∀ a ∈ A, f (point a) ≤ s) :
    f (point x) - s ≤ 2 * (L : ℝ) * convexDistance x A := by
  obtain ⟨y, hy, hbound⟩ := exists_pointHull_norm_le_convexDistance hx hA hAne
  have hle : pointHull A ⊆ {z ∈ D | f z ≤ s} := by
    apply convexHull_min ?_ (hf.convex_le s)
    rintro z ⟨a, ha, rfl⟩
    exact ⟨hAD a ha, hsub a ha⟩
  have hyD : y ∈ D := (hle hy).1
  have hys : f y ≤ s := (hle hy).2
  have hdist := hLip.dist_le_mul (point x) hxD y hyD
  have habs : |f (point x) - f y| ≤ (L : ℝ) * ‖point x - y‖ := by
    simpa only [Real.dist_eq, dist_eq_norm] using! hdist
  calc
    f (point x) - s ≤ f (point x) - f y := by linarith
    _ ≤ |f (point x) - f y| := le_abs_self _
    _ ≤ (L : ℝ) * ‖point x - y‖ := habs
    _ ≤ (L : ℝ) * (2 * convexDistance x A) :=
      mul_le_mul_of_nonneg_left hbound L.coe_nonneg
    _ = 2 * (L : ℝ) * convexDistance x A := by ring

end NumStability.HDP.Probability.ConvexDistance.Geometry
