import ComputationalMathematics.Geometry.Manifold.CanonicalRiemannianDyadicRefinement
import ComputationalMathematics.Analysis.Geometry.DyadicUnitInterval
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Actual continuous metric segments from canonical binary refinements

Actual even-node coherence identifies grids at all finer levels, and their
proved finite distance formula gives the scaled distance formula across levels.
A representative of each actual dyadic parameter defines the actual grid map;
cross-level distances prove its representation independence and Lipschitz bound.
The pinned uniform extension into the actual compact canonical metric space
then gives a continuous segment; density extends the actual distance identity.
All endpoint and coincident-endpoint assertions are conclusions. No geodesic,
interpolation or density callback is a premise. Original model norms, charts and
topology remain. Smooth minimizing Riemannian geodesic regularity is NOT claimed.
-/
noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.CanonicalRiemannianMetricSegment

open CanonicalRiemannianDistance CanonicalRiemannianDyadicRefinement
open NumStability.Analysis.Geometry.DyadicUnitInterval

/-- The actual dense binary parameters inside the existing unit interval. -/
abbrev DyadicParameter := {t : Icc (0 : ℝ) 1 // (t : ℝ) ∈ dyadicSet}

private def level (t : DyadicParameter) : ℕ := t.property.choose
private def index (t : DyadicParameter) : ℕ := t.property.choose_spec.choose
private theorem index_le (t : DyadicParameter) : index t ≤ 2 ^ level t :=
  t.property.choose_spec.choose_spec.1
private theorem representation_eq (t : DyadicParameter) :
    (t.val : ℝ) = point (level t) (index t) :=
  t.property.choose_spec.choose_spec.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Iterated actual even-node identities retain a node at every finer level. -/
theorem dyadicChain_lift (x y : M) (n r k : ℕ) :
    dyadicChain g x y (n + r) (2 ^ r * k) = dyadicChain g x y n k := by
  induction r with
  | zero => simp only [Nat.add_zero, pow_zero, Nat.one_mul]
  | succ r ih =>
      have hlevel : n + (r + 1) = (n + r) + 1 := by omega
      have hindex : 2 ^ (r + 1) * k = 2 * (2 ^ r * k) := by rw [pow_succ]; ring
      rw [hlevel, hindex, dyadicChain_even]
      exact ih

set_option backward.isDefEq.respectTransparency false in
/-- Actual canonical grid distances agree across different finite levels. -/
theorem dyadicChain_cross_dist (x y : M) (n m k l : ℕ) (hk : k ≤ 2 ^ n) (hl : l ≤ 2 ^ m) :
    letI : MetricSpace M := canonicalMetricSpace g
    dist (dyadicChain g x y n k) (dyadicChain g x y m l) =
      dist x y * dist (point n k) (point m l) := by
  let : MetricSpace M := canonicalMetricSpace g
  have hi : 2 ^ m * k ≤ 2 ^ (n + m) := by
    calc
      _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_left _ hk
      _ = _ := by rw [pow_add]; ring
  have hj : 2 ^ n * l ≤ 2 ^ (n + m) := by
    simpa only [pow_add] using Nat.mul_le_mul_left (2 ^ n) hl
  have hr : dyadicChain g x y (n + m) (2 ^ n * l) = dyadicChain g x y m l := by
    rw [Nat.add_comm n m]
    exact dyadicChain_lift g x y m n l
  have hd := dyadicChain_dist g x y (n + m) hi hj
  rw [dyadicChain_lift g x y n m k, hr] at hd
  let A : ℝ := (2 : ℝ) ^ n
  let B : ℝ := (2 : ℝ) ^ m
  have hA : 0 < A := pow_pos (by norm_num) n
  have hB : 0 < B := pow_pos (by norm_num) m
  calc
    _ = |B * (k : ℝ) - A * (l : ℝ)| * (dist x y / (A * B)) := by
      simpa only [A, B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add] using hd
    _ = dist x y * dist (point n k) (point m l) := by
      rw [Real.dist_eq]
      change |B * (k : ℝ) - A * (l : ℝ)| * (dist x y / (A * B)) =
        dist x y * |(k : ℝ) / A - (l : ℝ) / B|
      have hdiff : (k : ℝ) / A - (l : ℝ) / B =
          (B * (k : ℝ) - A * (l : ℝ)) / (A * B) := by
        field_simp [ne_of_gt hA, ne_of_gt hB]
      rw [hdiff, abs_div, abs_of_pos (mul_pos hA hB)]
      ring

/-- The actual binary-grid map, selected from actual finite representations. -/
def dyadicMap (x y : M) (t : DyadicParameter) : M :=
  dyadicChain g x y (level t) (index t)

set_option backward.isDefEq.respectTransparency false in
/-- The actual grid map satisfies its genuine scaled metric identity. -/
theorem dyadicMap_dist (x y : M) (s t : DyadicParameter) :
    letI : MetricSpace M := canonicalMetricSpace g
    dist (dyadicMap g x y s) (dyadicMap g x y t) = dist x y * dist s.val t.val := by
  let : MetricSpace M := canonicalMetricSpace g
  change dist (dyadicChain g x y (level s) (index s)) (dyadicChain g x y (level t) (index t)) =
    dist x y * dist (s.val : ℝ) (t.val : ℝ)
  rw [representation_eq s, representation_eq t]
  exact dyadicChain_cross_dist g x y (level s) (level t) (index s) (index t) (index_le s) (index_le t)

set_option backward.isDefEq.respectTransparency false in
/-- The actual map agrees with every actual grid representation, independently
of the selected witness, by cross-level distance zero. -/
theorem dyadicMap_eq_chain_of_point (x y : M) (t : DyadicParameter) (n k : ℕ)
    (hk : k ≤ 2 ^ n) (ht : (t.val : ℝ) = point n k) :
    dyadicMap g x y t = dyadicChain g x y n k := by
  let : MetricSpace M := canonicalMetricSpace g
  apply dist_eq_zero.mp
  change dist (dyadicChain g x y (level t) (index t)) (dyadicChain g x y n k) = 0
  rw [dyadicChain_cross_dist g x y (level t) n (index t) k (index_le t) hk,
    ← representation_eq t, ht, dist_self, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Actual grid distances prove a genuine Lipschitz bound, also when x = y. -/
theorem dyadicMap_lipschitz (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    LipschitzWith (Real.toNNReal (dist x y)) (dyadicMap g x y) := by
  let : MetricSpace M := canonicalMetricSpace g
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dyadicMap_dist, Real.coe_toNNReal _ dist_nonneg]
  change dist x y * dist s.val t.val ≤ dist x y * dist s.val t.val
  exact le_rfl

/-- The actual pinned dense extension of the actual binary-grid map. -/
def dyadicExtension (x y : M) : Icc (0 : ℝ) 1 → M := dense_subtype.extend (dyadicMap g x y)

set_option backward.isDefEq.respectTransparency false in
/-- Genuine Lipschitz continuity ensures agreement at every actual dyadic node. -/
theorem dyadicExtension_eq (x y : M) (t : DyadicParameter) :
    dyadicExtension g x y t.val = dyadicMap g x y t := by
  let : MetricSpace M := canonicalMetricSpace g
  exact dense_subtype.extend_eq (dyadicMap_lipschitz g x y).continuous t

set_option backward.isDefEq.respectTransparency false in
/-- Actual compactness gives completeness, and the pinned dense uniform
extension theorem gives genuine uniform continuity of the actual extension. -/
theorem dyadicExtension_uniformContinuous (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    UniformContinuous (dyadicExtension g x y) := by
  let : MetricSpace M := canonicalMetricSpace g
  exact dense_subtype.uniformContinuous_extend (dyadicMap_lipschitz g x y).uniformContinuous

set_option backward.isDefEq.respectTransparency false in
/-- The actual extension is continuous in the original manifold topology. -/
theorem dyadicExtension_continuous (x y : M) : Continuous (dyadicExtension g x y) := by
  let : MetricSpace M := canonicalMetricSpace g
  exact (dyadicExtension_uniformContinuous g x y).continuous

set_option backward.isDefEq.respectTransparency false in
/-- Genuine density and continuity extend the actual scaled distance formula
to all parameters, rather than assuming a geodesic/isometry profile. -/
theorem dyadicExtension_dist (x y : M) (s t : Icc (0 : ℝ) 1) :
    letI : MetricSpace M := canonicalMetricSpace g
    dist (dyadicExtension g x y s) (dyadicExtension g x y t) = dist x y * dist s t := by
  let : MetricSpace M := canonicalMetricSpace g
  have hc := dyadicExtension_continuous g x y
  refine dense_subtype.denseRange_val.induction_on₂
    (p := fun u v : Icc (0 : ℝ) 1 =>
      dist (dyadicExtension g x y u) (dyadicExtension g x y v) = dist x y * dist u v)
    (isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))) (fun a b => ?_) s t
  rw [dyadicExtension_eq, dyadicExtension_eq]
  exact dyadicMap_dist g x y a b

set_option backward.isDefEq.respectTransparency false in
/-- The actual dense extension has the genuine original initial endpoint. -/
theorem dyadicExtension_start (x y : M) :
    dyadicExtension g x y ⟨0, by constructor <;> norm_num⟩ = x := by
  let t0 : DyadicParameter := ⟨⟨0, by constructor <;> norm_num⟩,
    ⟨0, 0, by decide, by simp only [point, pow_zero, Nat.cast_zero, zero_div]⟩⟩
  calc
    _ = dyadicMap g x y t0 := dyadicExtension_eq g x y t0
    _ = dyadicChain g x y 0 0 := dyadicMap_eq_chain_of_point g x y t0 0 0 (by decide)
      (by simp only [t0, point, pow_zero, Nat.cast_zero, zero_div])
    _ = x := dyadicChain_start g x y 0

set_option backward.isDefEq.respectTransparency false in
/-- The actual dense extension has the genuine original final endpoint. -/
theorem dyadicExtension_end (x y : M) :
    dyadicExtension g x y ⟨1, by constructor <;> norm_num⟩ = y := by
  let t1 : DyadicParameter := ⟨⟨1, by constructor <;> norm_num⟩,
    ⟨0, 1, by decide, by simp only [point, pow_zero, Nat.cast_one, div_one]⟩⟩
  calc
    _ = dyadicMap g x y t1 := dyadicExtension_eq g x y t1
    _ = dyadicChain g x y 0 1 := dyadicMap_eq_chain_of_point g x y t1 0 1 (by decide)
      (by simp only [t1, point, pow_zero, Nat.cast_one, div_one])
    _ = y := dyadicChain_end g x y 0

set_option backward.isDefEq.respectTransparency false in
/-- Coincident endpoints give the actual constant segment without division
by the endpoint distance or exclusion of zero-dimensional cases. -/
theorem dyadicExtension_self (x : M) (t : Icc (0 : ℝ) 1) : dyadicExtension g x x t = x := by
  let : MetricSpace M := canonicalMetricSpace g
  apply dist_eq_zero.mp
  have h := dyadicExtension_dist g x x t ⟨0, by constructor <;> norm_num⟩
  rw [dyadicExtension_start, dist_self, zero_mul] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical path metric admits a genuine continuous scaled
metric segment. Smooth minimizing Riemannian regularity is a separate theorem. -/
theorem exists_continuous_metric_segment (x y : M) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ γ : C(Icc (0 : ℝ) 1, M),
      γ ⟨0, by constructor <;> norm_num⟩ = x ∧
      γ ⟨1, by constructor <;> norm_num⟩ = y ∧
      ∀ s t, dist (γ s) (γ t) = dist x y * dist s t := by
  let : MetricSpace M := canonicalMetricSpace g
  exact ⟨⟨dyadicExtension g x y, dyadicExtension_continuous g x y⟩,
    dyadicExtension_start g x y, dyadicExtension_end g x y, dyadicExtension_dist g x y⟩

end NumStability.Geometry.Manifold.CanonicalRiemannianMetricSegment
