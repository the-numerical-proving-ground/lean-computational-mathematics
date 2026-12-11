import ComputationalMathematics.HDP.Geometry.Grassmannian.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic

/-!
# Projection operator metrics on Euclidean subspaces

The distance between orthogonal projections defines the metric on ambient
subspaces and its fixed-rank Grassmannians. The resulting topology and Borel
structure agree with the explicit projection operator definitions.
-/

noncomputable section
open MeasureTheory
namespace NumStability.HDP.RealSubspace.ProjectionMetric
open NumStability.HDP.RealSubspace

/-- The actual Euclidean orthogonal projection determines its ambient subspace. -/
theorem projectionOperator_injective (n : ℕ) : Function.Injective (projectionOperator n) := by
  intro E F h
  change E.starProjection = F.starProjection at h
  apply SetLike.ext
  intro x
  rw [← E.starProjection_eq_self_iff, ← F.starProjection_eq_self_iff, h]

/-- An orthogonal projection is the unique subspace component with orthogonal remainder. -/
theorem projection_characterization (n : ℕ) (E : Subspace n) (x : Euclidean n) :
    projectionOperator n E x ∈ E ∧ x - projectionOperator n E x ∈ Eᗮ ∧
      ∀ y : Euclidean n, y ∈ E → x - y ∈ Eᗮ → y = projectionOperator n E x := by
  refine ⟨E.starProjection_apply_mem x, E.sub_starProjection_mem_orthogonal x, ?_⟩
  intro y hy hxy
  exact (E.eq_starProjection_of_mem_orthogonal hy hxy).symm

/-- The operator-projection distance is nonnegative. -/
theorem distance_nonneg (n : ℕ) (E F : Subspace n) : 0 ≤ projectionDistance n E F :=
  norm_nonneg _

/-- The operator-projection distance vanishes on the diagonal. -/
theorem distance_self (n : ℕ) (E : Subspace n) : projectionDistance n E E = 0 := by
  simp [projectionDistance]

/-- The operator-projection distance is symmetric. -/
theorem distance_comm (n : ℕ) (E F : Subspace n) :
    projectionDistance n E F = projectionDistance n F E := norm_sub_rev _ _

/-- The operator-projection distance satisfies the triangle inequality. -/
theorem distance_triangle (n : ℕ) (E F G : Subspace n) :
    projectionDistance n E G ≤ projectionDistance n E F + projectionDistance n F G :=
  by
  simpa only [projectionDistance, dist_eq_norm] using
    dist_triangle (projectionOperator n E) (projectionOperator n F) (projectionOperator n G)

/-- The operator-projection distance separates actual subspaces. -/
theorem distance_eq_zero_iff (n : ℕ) (E F : Subspace n) :
    projectionDistance n E F = 0 ↔ E = F := by
  rw [projectionDistance, norm_eq_zero, sub_eq_zero]
  exact (projectionOperator_injective n).eq_iff

/-- The metric induced by the injective ambient orthogonal-projection observation. -/
@[instance_reducible] def subspaceMetric (n : ℕ) : MetricSpace (Subspace n) :=
  MetricSpace.induced (projectionOperator n) (projectionOperator_injective n) inferInstance

/-- The induced ambient metric has the originally specified projection topology. -/
theorem subspaceMetric_topology (n : ℕ) :
    (subspaceMetric n).toUniformSpace.toTopologicalSpace = subspaceTopology n := rfl

/-- The same operator metric restricted to the exact-rank Grassmannian. -/
@[instance_reducible] def grassmannMetric (n m : ℕ) : MetricSpace (Grassmannian n m) :=
  MetricSpace.induced
    (fun E : Grassmannian n m => projectionOperator n E.val)
    ((projectionOperator_injective n).comp Subtype.val_injective) inferInstance

/-- The intrinsic metric distance is the literal Euclidean operator norm of the projection difference. -/
theorem grassmannMetric_dist (n m : ℕ) (E F : Grassmannian n m) :
    @dist (Grassmannian n m) (grassmannMetric n m).toDist E F =
      projectionDistance n E.val F.val := by
  change dist (projectionOperator n E.val) (projectionOperator n F.val) = _
  exact dist_eq_norm _ _

/-- The intrinsic metric Borel structure equals the actual relative projection Borel structure. -/
theorem grassmannMetric_borel (n m : ℕ) :
    @borel (Grassmannian n m) (grassmannMetric n m).toUniformSpace.toTopologicalSpace =
      grassmannBorel n m := by
  change @borel (Grassmannian n m)
      (TopologicalSpace.induced (fun E : Grassmannian n m => projectionOperator n E.val)
        inferInstance) = _
  rw [borel_comap, grassmannBorel, subspaceBorel, subspaceTopology, borel_comap,
    MeasurableSpace.comap_comp]
  rfl

end NumStability.HDP.RealSubspace.ProjectionMetric
end
