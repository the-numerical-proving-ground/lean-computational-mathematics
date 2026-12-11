import ComputationalMathematics.HDP.Metric.Sphere.Geometry

/-!
# Witnessed hemisphere neighborhoods

Equatorial witnesses give cap inclusions in Euclidean spheres, with a separate
threshold that also covers the two-point sphere.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere

namespace NumStability.HDP.Metric.Sphere.HemisphereNeighborhood

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An actual equator point: normalize the orthogonal component, using the
supplied tangent unit vector at a pole. No neighborhood hypothesis is assumed. -/
theorem equatorial_witness_dist_le_sqrt_two (x e v : E)
    (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hve : ⟪v, e⟫_ℝ = 0)
    (ha : 0 < ⟪x, e⟫_ℝ) :
    ∃ y : E, ‖y‖ = ‖x‖ ∧ ⟪y, e⟫_ℝ = 0 ∧
      dist x y ≤ Real.sqrt 2 * ⟪x, e⟫_ℝ := by
  let a : ℝ := ⟪x, e⟫_ℝ
  let w : E := x - a • e
  have hwinner : ⟪w, e⟫_ℝ = 0 := by
    dsimp [w, a]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  have hw_sq : ‖w‖ ^ 2 = ‖x‖ ^ 2 - a ^ 2 := by
    dsimp [w]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs]
    simp only [mul_one, sq_abs]
    dsimp [a]
    ring
  have hxa : ⟪x, w⟫_ℝ = ‖w‖ ^ 2 := by
    dsimp [w]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change ‖x‖ ^ 2 - a * a = ‖x - a • e‖ ^ 2
    change ‖w‖ ^ 2 = ‖x‖ ^ 2 - a ^ 2 at hw_sq
    nlinarith
  have hapos : 0 < a := ha
  suffices hex : ∃ y : E, ‖y‖ = ‖x‖ ∧ ⟪y, e⟫_ℝ = 0 ∧
      dist x y ^ 2 ≤ 2 * a ^ 2 by
    rcases hex with ⟨y, hy, hye, hd⟩
    refine ⟨y, hy, hye, ?_⟩
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hapos.le)).1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hd
  by_cases hw : w = 0
  · have hxe : x = a • e := sub_eq_zero.mp hw
    have hnorm : ‖x‖ = a := by
      rw [hxe, norm_smul, he, Real.norm_eq_abs, abs_of_pos hapos, mul_one]
    let y : E := ‖x‖ • v
    have hy : ‖y‖ = ‖x‖ := by simp [y, norm_smul, hv]
    have hye : ⟪y, e⟫_ℝ = 0 := by
      dsimp only [y]
      rw [real_inner_smul_left, hve, mul_zero]
    have hxy : ⟪x, y⟫_ℝ = 0 := by
      rw [hxe]
      dsimp [y]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm v e, hve]
      ring
    refine ⟨y, hy, hye, ?_⟩
    rw [dist_eq_norm, norm_sub_sq_real, hy, hxy, hnorm]
    nlinarith
  · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let y : E := (‖x‖ / ‖w‖) • w
    have hy : ‖y‖ = ‖x‖ := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg x) hwp.le)]
      exact div_mul_cancel₀ ‖x‖ hwp.ne'
    have hye : ⟪y, e⟫_ℝ = 0 := by
      dsimp only [y]
      rw [real_inner_smul_left, hwinner, mul_zero]
    have hxy : ⟪x, y⟫_ℝ = ‖x‖ * ‖w‖ := by
      dsimp only [y]
      rw [real_inner_smul_right, hxa]
      field_simp [hwp.ne']
    have hwr : ‖w‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg w) (norm_nonneg x)).1
      nlinarith [sq_nonneg a]
    have hprod : ‖w‖ ^ 2 ≤ ‖x‖ * ‖w‖ := by
      nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hwr)]
    refine ⟨y, hy, hye, ?_⟩
    rw [dist_eq_norm, norm_sub_sq_real, hy, hxy]
    nlinarith

/-- With a tangent unit vector the factor sqrt(2) is attained by an explicit witness. -/
theorem hemisphere_factor_sqrt_two (x e v : E)
    (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hve : ⟪v, e⟫_ℝ = 0)
    {t : ℝ} (ht : 0 ≤ t) (hcoord : ⟪x, e⟫_ℝ ≤ t / Real.sqrt 2) :
    ∃ y : E, ‖y‖ = ‖x‖ ∧ ⟪y, e⟫_ℝ ≤ 0 ∧ dist x y ≤ t := by
  by_cases hx : ⟪x, e⟫_ℝ ≤ 0
  · exact ⟨x, rfl, hx, by simpa using ht⟩
  · rcases equatorial_witness_dist_le_sqrt_two x e v he hv hve (lt_of_not_ge hx) with
      ⟨y, hy, hye, hd⟩
    refine ⟨y, hy, le_of_eq hye, hd.trans ?_⟩
    have h := (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp hcoord
    simpa only [mul_comm] using h
end InnerProduct

/-- The closed half of the sphere of radius `√n` on which the first coordinate is nonpositive. -/
def firstHemisphere (n : ℕ) (hn : 0 < n) :
    Set (RadiusSphere (EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ))) :=
  {x | x.val (⟨0, hn⟩ : Fin n) ≤ 0}

/-- A cap of height at most half the radius of the neighborhood lies in it. -/
theorem half_threshold_inclusion (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    {x : RadiusSphere (EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ)) |
      x.val (⟨0, hn⟩ : Fin n) ≤ t / 2} ⊆
      closedRadiusNeighborhood (firstHemisphere n hn) t := by
  intro x hx
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hcoord : ⟪x.val, e⟫_ℝ = x.val (⟨0, hn⟩ : Fin n) := by
    simp [e, EuclideanSpace.inner_single_right]
  rcases NumStability.HDP.Metric.Sphere.Geometry.hemisphere_factor_two
      x.val e he ht (by simpa only [hcoord, Set.mem_ofPred_eq] using hx) with ⟨y, hy, hye, hd⟩
  refine ⟨⟨y, hy.trans x.property⟩, ?_, hd⟩
  change y (⟨0, hn⟩ : Fin n) ≤ 0
  simpa [e, EuclideanSpace.inner_single_right] using hye

/-- In ambient dimension at least two, the cap threshold is t / sqrt(2). -/
theorem sqrt_two_threshold_inclusion (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    {x : RadiusSphere (EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ)) |
      x.val (⟨0, by omega⟩ : Fin n) ≤ t / Real.sqrt 2} ⊆
      closedRadiusNeighborhood (firstHemisphere n (by omega)) t := by
  intro x hx
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 1
  have he : ‖e‖ = 1 := by simp [e]
  have hv : ‖v‖ = 1 := by simp [v]
  have hve : ⟪v, e⟫_ℝ = 0 := by
    simp [v, e, i0, i1, EuclideanSpace.inner_single_left]
  have hcoord : ⟪x.val, e⟫_ℝ = x.val i0 := by
    simp [e, EuclideanSpace.inner_single_right]
  rcases hemisphere_factor_sqrt_two x.val e v he hv hve ht
      (by simpa only [hcoord, Set.mem_ofPred_eq] using hx) with ⟨y, hy, hye, hd⟩
  refine ⟨⟨y, hy.trans x.property⟩, ?_, hd⟩
  change y i0 ≤ 0
  simpa [e, EuclideanSpace.inner_single_right] using hye

/-- A dimension-dependent threshold for caps in closed hemisphere neighborhoods. -/
def piecewiseThreshold (n : ℕ) (t : ℝ) : ℝ :=
  if n = 1 then t / 2 else t / Real.sqrt 2

/-- Both compiled dimension ranges combined without dropping any positive n. -/
theorem piecewise_threshold_inclusion (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    {x : RadiusSphere (EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ)) |
      x.val (⟨0, hn⟩ : Fin n) ≤ piecewiseThreshold n t} ⊆
      closedRadiusNeighborhood (firstHemisphere n hn) t := by
  by_cases h : n = 1
  · simpa only [piecewiseThreshold, ite_eq_left h] using half_threshold_inclusion n hn t ht
  · have hn2 : 2 ≤ n := by omega
    simpa only [piecewiseThreshold, ite_eq_right h] using sqrt_two_threshold_inclusion n hn2 t ht


end NumStability.HDP.Metric.Sphere.HemisphereNeighborhood
