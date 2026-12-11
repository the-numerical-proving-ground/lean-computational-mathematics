import ComputationalMathematics.Analysis.Geometry.CoordinateConnectionTrace
import ComputationalMathematics.Analysis.Geometry.EuclideanWeightedDivergence
import Mathlib.LinearAlgebra.Trace

/-!
# Actual trace divergence of the constructed coordinate connection

The covariant endomorphism is the actual coordinate covariant derivative in
its first direction. Its literal linear-map trace equals the weighted divergence
of the actual square-root determinant density. This binds the connection to the
actual trace-based Euclidean integration API. All finite coordinate models,
including empty, are included. No divergence or desired identity is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped BigOperators Matrix Topology Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open CoordinateKoszul CoordinateMetricDerivative CoordinateCovariantDerivative
open CoordinateConnectionTrace EuclideanWeightedDivergence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual covariant derivative, as a linear endomorphism of directions. -/
def covariantEndomorphism (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) :
    CoordinateVector ι →ₗ[ℝ] CoordinateVector ι :=
  (fderiv ℝ W p).toLinearMap + (coordinateCoefficient G p).flip (W p)

@[simp]
theorem covariantEndomorphism_apply (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p u : CoordinateVector ι) :
    covariantEndomorphism G W p u = covariantDerivative G (fun _ => u) W p := rfl

/-- The literal basis-independent linear-map trace of the constructed operator. -/
def covariantDivergence (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) : ℝ :=
  LinearMap.trace ℝ (CoordinateVector ι) (covariantEndomorphism G W p)

/-- Standard coordinates evaluate the actual trace, rather than defining it. -/
theorem covariantDivergence_eq_sum (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι) :
    covariantDivergence G W p =
      ∑ i, covariantDerivative G (fun _ => Pi.single i 1) W p i := by
  rw [covariantDivergence, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, covariantEndomorphism_apply]

/-- The same standard coordinates evaluate the literal trace of actual DW. -/
theorem divergence_eq_sum (W : CoordinateVector ι → CoordinateVector ι)
    (p : CoordinateVector ι) :
    divergence W p = ∑ i, fderiv ℝ W p (Pi.single i 1) i := by
  change LinearMap.trace ℝ (CoordinateVector ι) (fderiv ℝ W p).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, ContinuousLinearMap.coe_coe]

/-- The actual connection trace is the actual weighted trace divergence for
its own metric density. No measure or integration identity is supplied. -/
theorem covariantDivergence_eq_weightedDivergence
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (W : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hW : DifferentiableAt ℝ W p)
    (hpos : (G p).PosDef) (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) :
    covariantDivergence G W p =
      weightedDivergence (fun q => Real.sqrt (G q).det) W p := by
  rw [covariantDivergence_eq_sum, covariantDerivative_trace_weighted G W p hG hW hpos hS]
  unfold weightedDivergence
  rw [divergence_eq_sum]

end NumStability.Analysis.Geometry.CoordinateCovariantDivergence
