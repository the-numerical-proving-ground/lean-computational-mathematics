import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Zero trace for an endomorphism skew with respect to a nondegenerate metric

Multiplying the literal matrix skew relation by the actual inverse metric and
using cyclic trace proves zero trace. The endomorphism theorem derives that
matrix relation by testing the actual pairing on standard coordinate vectors.
No replacement norm or orthonormal-frame hypothesis is used; empty finite
coordinates are included.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix
namespace NumStability.Analysis.InnerProductSpace.MetricSkewTrace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal matrix skew relation for an invertible metric forces zero
trace, by actual inverse multiplication and cyclic trace. -/
theorem matrix_trace_eq_zero_of_metric_skew
    (G A : Matrix ι ι ℝ) (hG : IsUnit G.det)
    (hskew : A.transpose * G + G * A = 0) : A.trace = 0 := by
  have hm : A.transpose + G * A * G⁻¹ = 0 := by
    have h := congrArg (fun B : Matrix ι ι ℝ => B * G⁻¹) hskew
    simpa only [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG,
      Matrix.mul_one, Matrix.zero_mul] using h
  have ht := congrArg Matrix.trace hm
  rw [Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul G hG, Matrix.one_mul, Matrix.trace_zero] at ht
  linarith

/-- Actual skewness for the genuine positive metric pairing forces zero
basis-independent linear-map trace. The norm on the coordinate space is unused. -/
theorem trace_eq_zero_of_metric_skew
    (G : Matrix ι ι ℝ) (hG : G.PosDef) (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hskew : ∀ u v, A u ⬝ᵥ (G *ᵥ v) + u ⬝ᵥ (G *ᵥ A v) = 0) :
    LinearMap.trace ℝ (ι → ℝ) A = 0 := by
  let B := LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) A
  have hb (i j : ι) : B i j = A (Pi.single j 1) i := by
    simp only [B, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  have hm : B.transpose * G + G * B = 0 := by
    ext i j
    have h := hskew (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    rw [Matrix.mulVec_single_one, single_one_dotProduct] at h
    simp only [Matrix.mulVec, Matrix.col_apply, dotProduct] at h
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, hb] using h
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι)]
  exact matrix_trace_eq_zero_of_metric_skew G B (isUnit_iff_ne_zero.mpr hG.det_pos.ne') hm

end NumStability.Analysis.InnerProductSpace.MetricSkewTrace
