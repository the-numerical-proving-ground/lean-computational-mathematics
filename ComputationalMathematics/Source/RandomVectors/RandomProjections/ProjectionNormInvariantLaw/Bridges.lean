import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormInvariantLaw.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormLipschitzTail.Signature
import ComputationalMathematics.HDP.Metric.Sphere.CoordinateLaw
import ComputationalMathematics.Analysis.TestMatrices.Orthogonal.OrthogonalSphere
import Mathlib.Tactic

/-!
# Coordinate and metric-sphere forms of projection norms

Identities linking the coordinate formulation with the unit sphere as a metric subspace of
`ℝⁿ`: the coordinate length of `P x` is the norm of the projected vector, the coordinate length
of `x - y` is the distance between the corresponding points of the sphere, and the coordinate
projection condition agrees with `IsProjector`. The coordinate sphere, its lifts to the metric
sphere and the characterization of its uniform law come from
`NumStability.HDP.Metric.Sphere.Coordinates`, whose coordinate definitions agree
definitionally with the ones used here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.ProjectionNormInvariantLaw
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Metric.Sphere.Coordinates (NSphere coordinates length_eq_norm)

theorem projectionNorm_eq (n : ℕ) (P : Mat n) (x : Vec n) :
    ProjectionNorm n P x =
      ‖NumStability.HDP.ProjectorMatrixGrassmannian.projectedVector n P
        (WithLp.toLp 2 x)‖ := by
  rw [ProjectionNorm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem chord_eq (n : ℕ) (x y : NSphere n) :
    Length n (fun i => coordinates n x.val i - coordinates n y.val i) = dist x y := by
  rw [show Length n (fun i => coordinates n x.val i - coordinates n y.val i) = _ from
    length_eq_norm n _, Subtype.dist_eq, dist_eq_norm]
  rfl

theorem projector_iff (n m : ℕ) (P : Mat n) :
    Projector n m P ↔ NumStability.HDP.ProjectorMatrixGrassmannian.IsProjector n m P := by
  constructor
  · rintro ⟨hs, hi, ht⟩
    refine ⟨?_, ?_, ht⟩
    · ext i j
      exact (hs i j).symm
    · ext i j
      exact hi i j
  · rintro ⟨hs, hi, ht⟩
    refine ⟨?_, ?_, ht⟩
    · intro i j
      exact (congrArg (fun M : Mat n => M i j) hs).symm
    · intro i j
      exact congrArg (fun M : Mat n => M i j) hi

end NumStability.HDP.Contract.ProjectionNormInvariantLaw
