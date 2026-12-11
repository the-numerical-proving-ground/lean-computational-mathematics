import ComputationalMathematics.Analysis.Geometry.ImmersionMetric
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The actual round metric on the unit sphere

The metric is induced by the actual inclusion into the ambient Euclidean
space, using the pinned stereographic manifold structure and its actual
differential. No metric, connection, curvature value or concentration profile
is supplied as an input. Intrinsic dimension zero is allowed for this generic
construction; connected-sphere applications will impose positive dimension.
-/
noncomputable section
open Metric Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace NumStability.Geometry.Sphere.RoundMetric
open NumStability.Analysis.Geometry.ImmersionMetric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

/-- The genuine differential of the sphere inclusion, in the existing model. -/
def tangentEmbedding (p : Metric.sphere (0 : V) 1) :
    TangentSpace (𝓡 d) p →L[ℝ] V :=
  mfderiv (𝓡 d) 𝓘(ℝ, V) (Subtype.val : Metric.sphere (0 : V) 1 → V) p

/-- The actual ambient differential is injective at every sphere point. -/
theorem tangentEmbedding_injective (p : Metric.sphere (0 : V) 1) :
    Function.Injective (tangentEmbedding (d := d) p) :=
  by convert! injective_mvfderiv_subtypeVal_sphere p

/-- The smooth positive-definite metric induced by the original inclusion. -/
def roundMetric : ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
    (fun p : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 d) p) :=
  inducedMetric (Subtype.val : Metric.sphere (0 : V) 1 → V)
    contMDiff_coe_sphere (fun p => tangentEmbedding_injective p)

/-- Literal ambient inner-product binding for the actual round metric. -/
theorem roundMetric_inner (p : Metric.sphere (0 : V) 1)
    (v w : TangentSpace (𝓡 d) p) :
    (roundMetric (V := V) (d := d)).inner p v w =
      inner ℝ (tangentEmbedding (d := d) p v) (tangentEmbedding (d := d) p w) := rfl

/-- The actual tangent range is precisely the ambient orthogonal hyperplane. -/
theorem tangentEmbedding_range (p : Metric.sphere (0 : V) 1) :
    (tangentEmbedding (d := d) p).range = (ℝ ∙ (p : V))ᗮ :=
  by convert! range_mvfderiv_subtypeVal p

/-- Every actual tangent velocity is perpendicular to the actual sphere point. -/
theorem tangentEmbedding_orthogonal (p : Metric.sphere (0 : V) 1)
    (v : TangentSpace (𝓡 d) p) :
    inner ℝ (tangentEmbedding (d := d) p v) (p : V) = 0 := by
  have hv : tangentEmbedding (d := d) p v ∈ (tangentEmbedding (d := d) p).range := ⟨v, rfl⟩
  rw [tangentEmbedding_range] at hv
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv

/-- Every perpendicular ambient vector is an actual tangent velocity. -/
theorem exists_tangentEmbedding (p : Metric.sphere (0 : V) 1) (v : V)
    (hv : v ∈ (ℝ ∙ (p : V))ᗮ) :
    ∃ u : TangentSpace (𝓡 d) p, tangentEmbedding (d := d) p u = v := by
  have hr : v ∈ (tangentEmbedding (d := d) p).range := by
    rw [tangentEmbedding_range]
    exact hv
  exact hr

end NumStability.Geometry.Sphere.RoundMetric
