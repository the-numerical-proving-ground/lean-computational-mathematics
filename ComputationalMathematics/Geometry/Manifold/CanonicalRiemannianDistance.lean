import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Basic

/-!
# Canonical path distance from the actual supplied smooth Riemannian metric

The supplied metric g determines the actual fiber norm used in path length.
Mathlib's infimum of genuine C1 path lengths then gives its canonical extended
distance. The assembled extended metric has the original manifold topology.
The canonical g-induced fiber structure is scoped inside these constructions;
no global instance or existing connection/curvature/operator norm is changed.
The original model and charts are retained, including dimension zero. Connected manifolds have finite distance, giving a genuine real metric with
the same topology. Existence of minimizing geodesics remains separate.
-/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace NumStability.Geometry.Manifold.CanonicalRiemannianDistance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- Actual length uses precisely the norm induced by the supplied g. This
local canonical Riemannian structure does not replace the model norm. -/
def canonicalPathELength (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.pathELength (𝓘(ℝ, E)) γ a b

/-- The canonical extended distance is the actual infimum of genuine C1 path
lengths, with precisely the norm determined by g. -/
def canonicalEDist (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist (𝓘(ℝ, E)) x y

set_option backward.isDefEq.respectTransparency false in
/-- The actual path-infimum distance vanishes on the diagonal. -/
theorem canonicalEDist_self (x : M) : canonicalEDist g x x = 0 := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_self

set_option backward.isDefEq.respectTransparency false in
/-- Reversing genuine paths proves symmetry of the actual path infimum. -/
theorem canonicalEDist_comm (x y : M) : canonicalEDist g x y = canonicalEDist g y x := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_comm

set_option backward.isDefEq.respectTransparency false in
/-- Genuine smooth path concatenation yields the actual triangle inequality. -/
theorem canonicalEDist_triangle (x y z : M) :
    canonicalEDist g x z ≤ canonicalEDist g x y + canonicalEDist g y z := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle

set_option backward.isDefEq.respectTransparency false in
/-- Any genuine C1 path bounds above the actual supplied-metric distance. -/
theorem canonicalEDist_le_length {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ, E)) 1 γ (Icc a b)) (hab : a ≤ b) :
    canonicalEDist g (γ a) (γ b) ≤ canonicalPathELength g γ a b := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab

set_option backward.isDefEq.respectTransparency false in
/-- Mathlib's genuine supplied-metric construction equips a regular Hausdorff
manifold with the actual path distance and its original topology. -/
@[instance_reducible] def canonicalEMetricSpace [T3Space M] : EMetricSpace M := by
  letI : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓘(ℝ, E)) ∞ E
      (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  exact EMetricSpace.ofRiemannianMetric (𝓘(ℝ, E)) M

set_option backward.isDefEq.respectTransparency false in
/-- The assembled structure uses exactly the actual g-path infimum. -/
theorem canonicalEMetricSpace_edist [T3Space M] (x y : M) :
    @edist M (canonicalEMetricSpace g).toEDist x y = canonicalEDist g x y := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original topology is retained literally by the canonical construction. -/
theorem canonicalEMetricSpace_topology [T3Space M] :
    (canonicalEMetricSpace g).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace M) := rfl


private theorem finite_edist_of_preconnected {X : Type*}
    [PseudoEMetricSpace X] [PreconnectedSpace X] (x y : X) : edist x y < ⊤ := by
  have hclopen : IsClopen (Metric.eball x (⊤ : ℝ≥0∞)) :=
    ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have he : Metric.eball x (⊤ : ℝ≥0∞) = univ :=
    hclopen.eq_univ ⟨x, by simp [Metric.eball]⟩
  have hy : y ∈ Metric.eball x (⊤ : ℝ≥0∞) := by rw [he]; exact mem_univ y
  change edist y x < ⊤ at hy
  rwa [edist_comm y x] at hy

set_option backward.isDefEq.respectTransparency false in
/-- In a preconnected manifold the actual path distance is finite. Its finite
component is genuinely clopen in the unchanged topology and contains x. -/
theorem canonicalEDist_lt_top [T3Space M] [PreconnectedSpace M] (x y : M) :
    canonicalEDist g x y < ⊤ := by
  let : EMetricSpace M := canonicalEMetricSpace g
  exact finite_edist_of_preconnected x y

set_option backward.isDefEq.respectTransparency false in
/-- The genuine finite canonical path distance defines a real metric on every
preconnected regular Hausdorff manifold, with the original topology. -/
@[instance_reducible] def canonicalMetricSpace [T3Space M] [PreconnectedSpace M] : MetricSpace M := by
  letI : EMetricSpace M := canonicalEMetricSpace g
  exact EMetricSpace.toMetricSpace (fun x y => (finite_edist_of_preconnected x y).ne)

set_option backward.isDefEq.respectTransparency false in
/-- The real metric is exactly the real value of the actual path infimum. -/
theorem canonicalMetricSpace_dist [T3Space M] [PreconnectedSpace M] (x y : M) :
    @dist M (canonicalMetricSpace g).toDist x y = (canonicalEDist g x y).toReal := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Conversion to a real metric retains the actual finite extended distance. -/
theorem canonicalMetricSpace_edist [T3Space M] [PreconnectedSpace M] (x y : M) :
    @edist M (canonicalMetricSpace g).toEDist x y = canonicalEDist g x y := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original manifold topology is literally retained by the real metric. -/
theorem canonicalMetricSpace_topology [T3Space M] [PreconnectedSpace M] :
    (canonicalMetricSpace g).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace M) := rfl

end NumStability.Geometry.Manifold.CanonicalRiemannianDistance
