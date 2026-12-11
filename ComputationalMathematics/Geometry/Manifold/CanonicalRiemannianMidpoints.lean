import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# Genuine approximate and exact canonical Riemannian metric midpoints

A genuine C1 near-minimizer for the actual g-path infimum
has an equal-distance point by IVT applied to the difference of its two
endpoint distances. Actual subpath-length bounds and additivity give the
approximate half-distance estimate. Compactness then minimizes the maximum
of the two endpoint distances and gives an exact metric midpoint. The local
g-induced fiber structure is used only for actual path length, exactly as in
the canonical-distance parent; original model norms, charts and topology remain.
No midpoint/geodesic/length-profile premise is supplied to the geometric
theorems. Smooth minimizing geodesic existence remains a separate obligation.
-/
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
namespace NumStability.Geometry.Manifold.CanonicalRiemannianMidpoints

open CanonicalRiemannianDistance

private theorem compact_midpoint_of_approx {X : Type*} [MetricSpace X] [CompactSpace X]
    (x y : X)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ z : X,
      dist x z = dist z y ∧ dist x z < dist x y / 2 + ε) :
    ∃ z : X, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  let F : X → ℝ := fun z => max (dist x z) (dist z y)
  have hF : Continuous F :=
    (continuous_const.dist continuous_id).max (continuous_id.dist continuous_const)
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ hF.continuousOn
  have hb : F m ≤ dist x y / 2 := by
    by_contra h
    have hgap : 0 < (F m - dist x y / 2) / 2 := by linarith [lt_of_not_ge h]
    obtain ⟨z, hz, hsmall⟩ := happrox ((F m - dist x y / 2) / 2) hgap
    have hzF : F z = dist x z := by simp only [F, ← hz, max_self]
    have hmin := hm (mem_univ z)
    change F m ≤ F z at hmin
    rw [hzF] at hmin
    linarith
  have hleft : dist x m ≤ dist x y / 2 := (le_max_left _ _).trans hb
  have hright : dist m y ≤ dist x y / 2 := (le_max_right _ _).trans hb
  have htri := dist_triangle x m y
  exact ⟨m, by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Additivity is the genuine path-length integral identity for the same
actual g-induced path norm used by canonical distance. -/
theorem canonicalPathELength_add (γ : ℝ → M) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    canonicalPathELength g γ a b + canonicalPathELength g γ b c =
      canonicalPathELength g γ a c := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) := ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add (M := M) (I := 𝓘(ℝ, E)) (γ := γ) hab hbc

variable [T3Space M] [PreconnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- A genuine C1 near-minimizer and actual subpath length estimates give an
exactly equidistant approximate midpoint for the actual canonical metric. -/
theorem exists_equidistant_approx_midpoint (x y : M) (ε : ℝ) (hε : 0 < ε) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ z : M, dist x z = dist z y ∧ dist x z < dist x y / 2 + ε := by
  let : MetricSpace M := canonicalMetricSpace g
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) := ⟨g.toRiemannianMetric⟩
  have hr : Manifold.riemannianEDist (𝓘(ℝ, E)) x y < ENNReal.ofReal (dist x y + 2 * ε) := by
    change canonicalEDist g x y < _
    rw [← canonicalMetricSpace_edist g x y, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2 (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγsmooth, hγlength, _, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr (a := (0 : ℝ)) (b := 1) zero_lt_one
  let F : ℝ → ℝ := fun t => dist x (γ t) - dist (γ t) y
  have hF : Continuous F :=
    (continuous_const.dist hγsmooth.continuous).sub (hγsmooth.continuous.dist continuous_const)
  have hF0 : F 0 ≤ 0 := by
    dsimp only [F]
    rw [hγ0, dist_self]
    linarith [dist_nonneg (x := x) (y := y)]
  have hF1 : 0 ≤ F 1 := by
    dsimp only [F]
    rw [hγ1, dist_self, sub_zero]
    exact dist_nonneg
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc zero_le_one hF.continuousOn ⟨hF0, hF1⟩
  have heq : dist x (γ t) = dist (γ t) y := sub_eq_zero.mp hFt
  have hleft : canonicalEDist g x (γ t) ≤ canonicalPathELength g γ 0 t := by
    simpa only [hγ0] using canonicalEDist_le_length g hγsmooth.contMDiffOn ht.1
  have hright : canonicalEDist g (γ t) y ≤ canonicalPathELength g γ t 1 := by
    simpa only [hγ1] using canonicalEDist_le_length g hγsmooth.contMDiffOn ht.2
  have hsum : canonicalEDist g x (γ t) + canonicalEDist g (γ t) y <
      ENNReal.ofReal (dist x y + 2 * ε) := by
    calc
      _ ≤ canonicalPathELength g γ 0 t + canonicalPathELength g γ t 1 := add_le_add hleft hright
      _ = canonicalPathELength g γ 0 1 := canonicalPathELength_add g γ ht.1 ht.2
      _ < _ := hγlength
  have hsum' : ENNReal.ofReal (dist x (γ t) + dist (γ t) y) <
      ENNReal.ofReal (dist x y + 2 * ε) := by
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg]
    simpa only [← canonicalMetricSpace_edist g x (γ t),
      ← canonicalMetricSpace_edist g (γ t) y, edist_dist] using hsum
  have hreal := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg dist_nonneg dist_nonneg)).1 hsum'
  exact ⟨γ t, heq, by linarith⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compactness upgrades actual approximate canonical metric midpoints to
genuine exact metric midpoints, without claiming smooth minimizing geodesics. -/
theorem exists_midpoint [CompactSpace M] (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ z : M, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  let : MetricSpace M := canonicalMetricSpace g
  exact compact_midpoint_of_approx x y (fun ε hε => exists_equidistant_approx_midpoint g x y ε hε)

set_option backward.isDefEq.respectTransparency false in
/-- The actual midpoint divides the actual canonical distance into two equal
parts whose sum is that distance, including coincident points and dimension zero. -/
theorem exists_segment_midpoint [CompactSpace M] (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ z : M, dist x z = dist z y ∧ dist x z + dist z y = dist x y := by
  let : MetricSpace M := canonicalMetricSpace g
  obtain ⟨z, hx, hy⟩ := exists_midpoint g x y
  exact ⟨z, hx.trans hy.symm, by rw [hx, hy]; ring⟩

end NumStability.Geometry.Manifold.CanonicalRiemannianMidpoints
