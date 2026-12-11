import ComputationalMathematics.Geometry.Manifold.Sphere.OrthonormalCoordinates
import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Density
import ComputationalMathematics.Geometry.Manifold.ChartDensityChangeOfVariables

/-!
# Actual round-sphere Riemannian volume density

The original metric's actual Gram determinant and its positive square root
are evaluated in a genuine orthonormal model basis. This identifies the
literal Riemannian chart density with the already-proved stereographic area
density, without assuming a measure or volume characterization.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators
namespace NumStability.Geometry.Sphere.RoundVolumeDensity
open NumStability.Geometry.Manifold.BasisChartCoordinates
open NumStability.Geometry.Manifold.MetricChartDensity
open NumStability.Geometry.Manifold.ChartDensityChangeOfVariables
open NumStability.Analysis.Geometry.StereographicConformalFactor
open NumStability.Analysis.Geometry.StereographicConformalPullback
open NumStability.Analysis.Geometry.StereographicConformalMatrix
open NumStability.Geometry.Sphere.RoundMetric OrthonormalCoordinates Stereographic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The original metric's actual inverse-chart Gram matrix. -/
theorem metricChartGram_inverse (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) (y : EuclideanSpace ℝ (Fin d)) :
    metricChartGram (roundMetric (V := V) (d := d)) e.toBasis a
      ((chartAt (EuclideanSpace ℝ (Fin d)) a).symm y) =
      chartFactor y ^ 2 • (1 : Matrix ι ι ℝ) := by
  have h := congrArg (fun G : (ι → ℝ) → Matrix ι ι ℝ => G (e.toBasis.equivFunL y))
    (basisCoordinateMetric_eq e a)
  simpa [basisCoordinateMetric, matrixMetric, pulledFactor, factor, inverseBasisMap,
    chartFactor] using h

/-- The actual Riemannian volume density is precisely the true
inverse-stereographic chart density in intrinsic dimension d. -/
theorem coordinateDensity_eq_chartDensity
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) (y : EuclideanSpace ℝ (Fin d)) :
    coordinateDensity (roundMetric (V := V) (d := d)) e.toBasis a y = chartDensity d y := by
  have hcard : Fintype.card ι = d := by
    simpa only [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis e.toBasis).symm
  unfold coordinateDensity metricChartDensity
  rw [metricChartGram_inverse, Matrix.det_smul, Matrix.det_one, mul_one, hcard]
  have hpow : (chartFactor y ^ 2) ^ d = (chartFactor y ^ d) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 d]
  change Real.sqrt ((chartFactor y ^ 2) ^ d) = chartFactor y ^ d
  rw [hpow, Real.sqrt_sq (pow_nonneg (chartFactor_pos y).le d)]

end NumStability.Geometry.Sphere.RoundVolumeDensity
