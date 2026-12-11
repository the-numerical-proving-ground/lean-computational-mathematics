import ComputationalMathematics.Geometry.Manifold.Sphere.StereographicMetric
import ComputationalMathematics.Geometry.Manifold.BasisChartCoordinates
import ComputationalMathematics.Analysis.Geometry.StereographicConformalMatrix

/-!
# Actual orthonormal coordinates of the round sphere

The actual inverse finite-basis map is continuous for the original Pi norm.
Its Gram identity is proved from actual orthonormality. The original round
metric's actual chart coefficients are then the literal scalar matrix family;
no coordinate-map, metric or curvature profile is supplied.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators
namespace NumStability.Geometry.Sphere.OrthonormalCoordinates
open NumStability.Geometry.Manifold.BasisChartCoordinates
open NumStability.Geometry.Manifold.MetricChartDensity
open NumStability.Analysis.Geometry.StereographicConformalMatrix
open NumStability.Geometry.Sphere.RoundMetric StereographicMetric

section Basis
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual inverse of the actual finite basis coordinate map. -/
def inverseBasisMap (e : OrthonormalBasis ι ℝ E) : (ι → ℝ) →L[ℝ] E :=
  e.toBasis.equivFunL.symm.toContinuousLinearMap

/-- Actual orthonormality proves the Gram identity required by the coordinate
calculation; it is not retained as a caller premise in the sphere application. -/
theorem inverseBasisMap_inner (e : OrthonormalBasis ι ℝ E) (u v : ι → ℝ) :
    inner ℝ (inverseBasisMap e u) (inverseBasisMap e v) = u ⬝ᵥ v := by
  change inner ℝ (e.toBasis.equivFun.symm u) (e.toBasis.equivFun.symm v) = _
  rw [e.toBasis.equivFun_symm_apply, e.toBasis.equivFun_symm_apply]
  simpa [dotProduct] using e.orthonormal.inner_sum u v Finset.univ
end Basis

section Sphere
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

set_option backward.defeqAttrib.useBackward true in
theorem chartAt_self (a : Metric.sphere (0 : V) 1) :
    (chartAt (EuclideanSpace ℝ (Fin d)) a) a = 0 := by
  change stereographic' d (-a) a = 0
  dsimp [stereographic']
  simp only [EmbeddingLike.map_eq_zero_iff]
  exact stereographic_neg_apply a

variable {ι : Type*} [Fintype ι]

theorem basisChartTarget_eq_univ (e : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) : basisChartTarget e a = Set.univ := by
  unfold basisChartTarget
  change e.equivFunL.symm ⁻¹' (stereographic' d (-a)).target = Set.univ
  rw [stereographic'_target, Set.preimage_univ]

variable [DecidableEq ι]

/-- Literal equality of the original round metric's actual matrix family and
the actual scalar matrix used in the genuine curvature calculation. -/
theorem basisCoordinateMetric_eq (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) :
    basisCoordinateMetric (roundMetric (V := V) (d := d)) e.toBasis a =
      matrixMetric (inverseBasisMap e) := by
  funext z
  ext i j
  change metricChartGram (roundMetric (V := V) (d := d)) e.toBasis a
      ((chartAt (EuclideanSpace ℝ (Fin d)) a).symm (e.toBasis.equivFunL.symm z)) i j = _
  rw [roundMetric_chartGram]
  change (4 / (‖e.toBasis.equivFunL.symm z‖ ^ 2 + 4) : ℝ) ^ 2 * inner ℝ (e i) (e j) =
    (4 / (‖e.toBasis.equivFunL.symm z‖ ^ 2 + 4) : ℝ) ^ 2 * (1 : Matrix ι ι ℝ) i j
  rw [e.inner_eq_ite, Matrix.one_apply]
end Sphere

end NumStability.Geometry.Sphere.OrthonormalCoordinates
