import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectionMetric
import ComputationalMathematics.Analysis.InnerProductSpace.RealProjectionMatrices
import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix

/-!
# The actual Grassmannian metric as a finite coordinate supremum

This formula uses the selected `grassmannMetric`, literal coordinates of the
actual orthogonal projections on coordinate unit vectors, and the coordinate unit sphere.
It applies in every ambient dimension and rank, including zero.
-/

noncomputable section

open scoped BigOperators

namespace NumStability.HDP.RealSubspace.ProjectionMetric

open NumStability.HDP.RealSubspace NumStability.RealProjection

/-- The selected intrinsic projection metric is the supremum of literal
Euclidean output lengths of the projection difference over the coordinate unit sphere. -/
theorem grassmannMetric_dist_eq_coordinate_sSup (n m : ℕ) (E F : Grassmannian n m) :
    @dist (Grassmannian n m) (grassmannMetric n m).toDist E F =
      sSup {q : ℝ | ∃ x : Fin n → ℝ, (∑ j, x j ^ 2) = 1 ∧
        q = Real.sqrt (∑ a, (∑ b,
          ((projectionOperator n E.val (EuclideanSpace.single b 1)) a -
            (projectionOperator n F.val (EuclideanSpace.single b 1)) a) * x b) ^ 2)} := by
  have hentry (V : Subspace n) (a b : Fin n) :
      subspaceProjectionMatrix n V a b =
        (projectionOperator n V (EuclideanSpace.single b 1)) a := by
    change subspaceProjectionMatrix n V a b =
      (V.starProjection (EuclideanSpace.single b 1)) a
    rw [← subspaceProjectionMatrix_action]
    change subspaceProjectionMatrix n V a b =
      ∑ j, subspaceProjectionMatrix n V a j * (EuclideanSpace.single b 1) j
    simp
  have hmatrix : NumStability.realMatrixContinuousLinearMap
      (subspaceProjectionMatrix n E.val - subspaceProjectionMatrix n F.val) =
      projectionOperator n E.val - projectionOperator n F.val := by
    apply ContinuousLinearMap.ext
    intro x
    change Matrix.toEuclideanLin
        (subspaceProjectionMatrix n E.val - subspaceProjectionMatrix n F.val) x = _
    rw [map_sub, LinearMap.sub_apply, subspaceProjectionMatrix_action,
      subspaceProjectionMatrix_action]
    rfl
  rw [grassmannMetric_dist, projectionDistance]
  simpa only [NumStability.realMatrixOperatorNorm, hmatrix, Matrix.sub_apply, hentry] using
    (NumStability.realMatrixOperatorNorm_eq_coordinate_sSup
      (subspaceProjectionMatrix n E.val - subspaceProjectionMatrix n F.val))

end NumStability.HDP.RealSubspace.ProjectionMetric
