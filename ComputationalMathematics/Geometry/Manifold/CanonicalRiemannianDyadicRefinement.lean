import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianMidpoints
import ComputationalMathematics.Analysis.Geometry.MetricChainRigidity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Actual binary refinement of canonical Riemannian metric midpoints

Every inserted midpoint is chosen from the proved actual canonical midpoint
theorem, not supplied as a callback. Even nodes are retained exactly, odd nodes
are those actual midpoints, and the finite-chain rigidity theorem proves the
full scaled distance identity at every finite level. Original norms, charts
and the actual canonical metric topology are retained, including dimension zero
and coincident endpoints. No dense extension, metric geodesic or smooth
minimizing geodesic is asserted before its genuine remaining proof.
-/
noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.CanonicalRiemannianDyadicRefinement

open CanonicalRiemannianDistance CanonicalRiemannianMidpoints
open NumStability.Analysis.Geometry.MetricChainRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- An actual midpoint selected solely from the proved canonical existence. -/
def chosenMidpoint (x y : M) : M := (exists_midpoint g x y).choose

set_option backward.isDefEq.respectTransparency false in
/-- The genuine selected midpoint has the actual first half-distance. -/
theorem chosenMidpoint_left (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    dist x (chosenMidpoint g x y) = dist x y / 2 :=
  (exists_midpoint g x y).choose_spec.1

set_option backward.isDefEq.respectTransparency false in
/-- The genuine selected midpoint has the actual second half-distance. -/
theorem chosenMidpoint_right (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    dist (chosenMidpoint g x y) y = dist x y / 2 :=
  (exists_midpoint g x y).choose_spec.2

/-- One actual binary refinement, retaining even nodes and inserting actual
canonical metric midpoints at odd nodes. -/
def refine (f : ℕ → M) (k : ℕ) : M :=
  if k % 2 = 0 then f (k / 2)
  else chosenMidpoint g (f (k / 2)) (f (k / 2 + 1))

/-- Every old node is retained exactly, without a quotient or chosen equality. -/
theorem refine_even (f : ℕ → M) (k : ℕ) : refine g f (2 * k) = f k := by
  have hm : (2 * k) % 2 = 0 := by omega
  have hd : (2 * k) / 2 = k := by omega
  simp only [refine, hm, ite_eq_left, hd]

/-- Every inserted node is literally the genuine midpoint of its neighbors. -/
theorem refine_odd (f : ℕ → M) (k : ℕ) :
    refine g f (2 * k + 1) = chosenMidpoint g (f k) (f (k + 1)) := by
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp only [refine, hm, one_ne_zero, ite_false, hd]

set_option backward.isDefEq.respectTransparency false in
/-- Actual half-distance identities halve every finite step bound. -/
theorem refine_step_bound (f : ℕ → M) (N : ℕ) (a : ℝ) :
    letI : MetricSpace M := canonicalMetricSpace g
    (∀ k < N, dist (f k) (f (k + 1)) ≤ a) →
    ∀ k < 2 * N, dist (refine g f k) (refine g f (k + 1)) ≤ a / 2 := by
  let : MetricSpace M := canonicalMetricSpace g
  intro hstep k hk
  let j := k / 2
  by_cases hm : k % 2 = 0
  · have hrep : k = 2 * j := by omega
    have hj : j < N := by omega
    rw [hrep, refine_even, refine_odd, chosenMidpoint_left]
    linarith [hstep j hj]
  · have hrep : k = 2 * j + 1 := by omega
    have hj : j < N := by omega
    have hnext : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [hrep, hnext, refine_odd, refine_even, chosenMidpoint_right]
    linarith [hstep j hj]

/-- Actual finite binary grids, obtained by repeatedly refining the actual
two-endpoint chain. Values beyond the finite interval are harmless tails. -/
def dyadicChain (x y : M) : ℕ → ℕ → M
  | 0 => fun k => if k = 0 then x else y
  | n + 1 => refine g (dyadicChain x y n)

/-- Exact even-node coherence across consecutive binary levels. -/
theorem dyadicChain_even (x y : M) (n k : ℕ) :
    dyadicChain g x y (n + 1) (2 * k) = dyadicChain g x y n k :=
  refine_even g _ k

/-- Exact odd-node midpoint identity across consecutive binary levels. -/
theorem dyadicChain_odd (x y : M) (n k : ℕ) :
    dyadicChain g x y (n + 1) (2 * k + 1) =
      chosenMidpoint g (dyadicChain g x y n k) (dyadicChain g x y n (k + 1)) :=
  refine_odd g _ k

/-- Every actual binary grid begins at the actual original endpoint. -/
theorem dyadicChain_start (x y : M) (n : ℕ) : dyadicChain g x y n 0 = x := by
  induction n with
  | zero => simp [dyadicChain]
  | succ n ih =>
      have h := dyadicChain_even g x y n 0
      simpa only [Nat.mul_zero, ih] using h

/-- Every actual binary grid ends at the actual original endpoint. -/
theorem dyadicChain_end (x y : M) (n : ℕ) : dyadicChain g x y n (2 ^ n) = y := by
  induction n with
  | zero => simp only [pow_zero, dyadicChain, one_ne_zero, ite_false]
  | succ n ih =>
      rw [pow_succ, Nat.mul_comm (2 ^ n) 2, dyadicChain_even]
      exact ih

set_option backward.isDefEq.respectTransparency false in
/-- The actual grid step bound is the actual endpoint distance divided by
the binary mesh size; it is proved from actual midpoint half-distances. -/
theorem dyadicChain_step_bound (x y : M) (n : ℕ) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∀ k < 2 ^ n, dist (dyadicChain g x y n k) (dyadicChain g x y n (k + 1)) ≤
      dist x y / (2 : ℝ) ^ n := by
  let : MetricSpace M := canonicalMetricSpace g
  induction n with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      simp [dyadicChain]
  | succ n ih =>
      intro k hk
      have hk' : k < 2 * 2 ^ n := by simpa only [pow_succ, Nat.mul_comm (2 ^ n) 2] using hk
      have h := refine_step_bound g (dyadicChain g x y n) (2 ^ n)
        (dist x y / (2 : ℝ) ^ n) ih k hk'
      simpa only [dyadicChain, pow_succ, div_div] using h

set_option backward.isDefEq.respectTransparency false in
/-- Full pairwise distances of the actual finite binary grid, obtained from
genuine step bounds, exact endpoints and proved finite-chain rigidity. -/
theorem dyadicChain_dist (x y : M) (n : ℕ) {i j : ℕ} (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n) :
    letI : MetricSpace M := canonicalMetricSpace g
    dist (dyadicChain g x y n i) (dyadicChain g x y n j) =
      |(i : ℝ) - (j : ℝ)| * (dist x y / (2 : ℝ) ^ n) := by
  let : MetricSpace M := canonicalMetricSpace g
  have htotal : dist (dyadicChain g x y n 0) (dyadicChain g x y n (2 ^ n)) =
      ((2 ^ n : ℕ) : ℝ) * (dist x y / (2 : ℝ) ^ n) := by
    rw [dyadicChain_start, dyadicChain_end]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have hp : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
  exact dist_eq_abs_index_diff_mul _ (2 ^ n) (dist x y / (2 : ℝ) ^ n)
    (dyadicChain_step_bound g x y n) htotal hi hj

end NumStability.Geometry.Manifold.CanonicalRiemannianDyadicRefinement
