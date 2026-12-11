import ComputationalMathematics.Analysis.Geometry.StereographicConformalPullback
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricDerivative
import Mathlib.Algebra.Order.Star.Real

/-!
# Actual conformal metric matrix derivatives

The matrix is the literal pulled-back stereographic factor times the identity.
Its actual first and second derivatives use the original source norm and the
existing elementwise matrix norm. No jet or curvature datum is supplied.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.StereographicConformalMatrix
open StereographicConformalFactor StereographicConformalPullback CoordinateMetricDerivative

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [DecidableEq ι]

private def scalarToMatrix : ℝ →L[ℝ] Matrix ι ι ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight 1

/-- The conformal metric matrix: the pulled-back stereographic factor `pulledFactor A x` times
the identity matrix. -/
def matrixMetric (A : F →L[ℝ] E) (x : F) : Matrix ι ι ℝ := pulledFactor A x • 1

/-- The derivative of `matrixMetric A` at `x`, as a continuous linear map into matrices. -/
def matrixDerivative (A : F →L[ℝ] E) (x : F) : F →L[ℝ] Matrix ι ι ℝ :=
  (scalarToMatrix (ι := ι)).comp (pulledDerivative A x)

/-- The second derivative of `matrixMetric A`: the negated inner product pulled back along `A`,
times the identity matrix. -/
def matrixSecondDerivative (A : F →L[ℝ] E) : F →L[ℝ] F →L[ℝ] Matrix ι ι ℝ :=
  (ContinuousLinearMap.compL ℝ F ℝ (Matrix ι ι ℝ) (scalarToMatrix (ι := ι))).comp
    (-NumStability.Analysis.InnerProductSpace.Pullback.innerForm A)

theorem contDiff_matrixMetric (A : F →L[ℝ] E) :
    ContDiff ℝ ∞ (matrixMetric (ι := ι) A) :=
  (scalarToMatrix (ι := ι)).contDiff.comp (contDiff_pulledFactor A)

omit [Fintype ι] in
theorem matrixMetric_posDef (A : F →L[ℝ] E) (x : F) :
    (matrixMetric (ι := ι) A x).PosDef :=
  Matrix.PosDef.one.smul (factor_pos (A x))

omit [Fintype ι] in
theorem matrixMetric_zero (A : F →L[ℝ] E) : matrixMetric (ι := ι) A 0 = 1 := by
  simp only [matrixMetric, pulledFactor_zero, one_smul]

omit [Fintype ι] in
theorem hasFDerivAt_matrixMetric (A : F →L[ℝ] E) (x : F) :
    HasFDerivAt (matrixMetric (ι := ι) A) (matrixDerivative A x) x :=
  (scalarToMatrix (ι := ι)).hasFDerivAt.comp x (hasFDerivAt_pulledFactor A x)

omit [Fintype ι] in
theorem fderiv_matrixMetric (A : F →L[ℝ] E) (x : F) :
    fderiv ℝ (matrixMetric (ι := ι) A) x = matrixDerivative A x :=
  (hasFDerivAt_matrixMetric A x).fderiv

omit [Fintype ι] in
theorem matrixDerivative_zero (A : F →L[ℝ] E) : matrixDerivative (ι := ι) A 0 = 0 := by
  ext u i j
  change pulledDerivative A 0 u * (1 : Matrix ι ι ℝ) i j = 0
  rw [pulledDerivative_zero]
  simp only [zero_apply, zero_mul]

/-- This is the actual derivative of the actual first matrix derivative. -/
theorem hasFDerivAt_matrixDerivative_zero (A : F →L[ℝ] E) :
    HasFDerivAt (matrixDerivative (ι := ι) A) (matrixSecondDerivative A) (0 : F) := by
  let Q := ContinuousLinearMap.compL ℝ F ℝ (Matrix ι ι ℝ) (scalarToMatrix (ι := ι))
  have h := Q.hasFDerivAt.comp (0 : F) (hasFDerivAt_pulledDerivative_zero A)
  convert! h using 1

theorem fderiv2_matrixMetric_zero (A : F →L[ℝ] E) :
    fderiv ℝ (fderiv ℝ (matrixMetric (ι := ι) A)) (0 : F) = matrixSecondDerivative A := by
  have heq : fderiv ℝ (matrixMetric (ι := ι) A) = matrixDerivative A :=
    funext (fderiv_matrixMetric A)
  rw [heq]
  exact (hasFDerivAt_matrixDerivative_zero A).fderiv

theorem fderiv2_matrixMetric_zero_apply (A : F →L[ℝ] E) (u v : F) :
    fderiv ℝ (fderiv ℝ (matrixMetric (ι := ι) A)) (0 : F) u v =
      (-inner ℝ (A u) (A v)) • (1 : Matrix ι ι ℝ) := by
  rw [fderiv2_matrixMetric_zero]
  rfl

/-- The trilinear metric derivative used by the actual Koszul construction
vanishes at the original coordinate origin. -/
theorem metricDerivative_matrixMetric_zero (A : (ι → ℝ) →L[ℝ] E) :
    metricDerivative (matrixMetric (ι := ι) A) (0 : ι → ℝ) = 0 := by
  ext u v w
  simp [metricDerivative_apply, fderiv_matrixMetric, matrixDerivative_zero]

end NumStability.Analysis.Geometry.StereographicConformalMatrix
