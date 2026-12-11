import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Actual square-root determinant density derivative

The determinant is differentiated as a genuine continuous multilinear map
on rows. Its derivative is identified with the inverse-matrix trace formula
using actual row replacement and the nonsingular inverse. The square-root
chain rule then differentiates the actual density sqrt(det G).

Every finite index
type, including the empty one, is retained. The domain has its given norm;
matrices keep their default inherited function norms. No model or tangent
norm, global instance, density derivative or connection profile is supplied.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Analysis.InnerProductSpace.MetricDensityDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def detRows : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := (continuous_id : Continuous (fun A : Matrix ι ι ℝ => A)).matrix_det

/-- The actual inverse-trace functional, continuous for the original matrix norm. -/
def inverseTrace (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => Matrix.trace (A⁻¹ * H)
      map_add' := by
        intro H J
        rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by
        intro c H
        simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

@[simp]
theorem inverseTrace_apply (A H : Matrix ι ι ℝ) :
    inverseTrace A H = Matrix.trace (A⁻¹ * H) := rfl

private theorem detRows_linearDeriv_apply (A H : Matrix ι ι ℝ)
    (hA : A.det ≠ 0) :
    detRows.linearDeriv A H = A.det * Matrix.trace (A⁻¹ * H) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hprod : (H * A⁻¹) * A = H := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hunit, Matrix.mul_one]
  have hrow (i : ι) : H i = ∑ j, (H * A⁻¹) i j • A j := by
    funext k
    have h := congrArg (fun B : Matrix ι ι ℝ => B i k) hprod
    simpa only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  calc
    detRows.linearDeriv A H = ∑ i, (H * A⁻¹) i i * A.det := by
      rw [ContinuousMultilinearMap.linearDeriv_apply]
      apply Finset.sum_congr rfl
      intro i _hi
      change (A.updateRow i (H i)).det = (H * A⁻¹) i i * A.det
      rw [hrow i, Matrix.det_updateRow_sum, smul_eq_mul]
    _ = Matrix.trace (H * A⁻¹) * A.det := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    _ = A.det * Matrix.trace (A⁻¹ * H) := by
      rw [Matrix.trace_mul_comm]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- Jacobi's actual Fréchet derivative formula at every nonsingular real matrix. -/
theorem hasFDerivAt_det (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    HasFDerivAt (fun B : Matrix ι ι ℝ => B.det) (A.det • inverseTrace A) A := by
  have hderiv : detRows.linearDeriv A = A.det • inverseTrace A := by
    ext H
    change detRows.linearDeriv A H = A.det * inverseTrace A H
    rw [inverseTrace_apply]
    exact detRows_linearDeriv_apply A H hA
  have h : HasFDerivAt (fun B : Matrix ι ι ℝ => B.det) (detRows.linearDeriv A) A :=
    ContinuousMultilinearMap.hasFDerivAt (detRows (ι := ι)) A
  rwa [hderiv] at h

set_option backward.isDefEq.respectTransparency false in
/-- The density derivative is a genuine continuous linear functional obtained
from the determinant derivative and the square-root chain rule. -/
theorem hasFDerivAt_sqrt_det (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    HasFDerivAt (fun B : Matrix ι ι ℝ => Real.sqrt B.det)
      ((Real.sqrt A.det / 2) • inverseTrace A) A := by
  have hdet : 0 < A.det := hA.det_pos
  have hsqrt : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hdet
  have hcoefficient : (1 / (2 * Real.sqrt A.det)) * A.det = Real.sqrt A.det / 2 := by
    rw [div_mul_eq_mul_div₀, one_mul]
    apply (div_eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsqrt.ne')
      (by norm_num : (2 : ℝ) ≠ 0)).mpr
    nlinarith only [Real.sq_sqrt hdet.le]
  have h := (hasFDerivAt_det A hdet.ne').sqrt hdet.ne'
  simpa only [smul_smul, hcoefficient] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- For a genuinely differentiable matrix family, positive definiteness at
the actual point supplies the literal sqrt(det G) derivative. -/
theorem hasFDerivAt_sqrt_det_comp (G : E → Matrix ι ι ℝ)
    (G' : E →L[ℝ] Matrix ι ι ℝ) (x : E)
    (hG : HasFDerivAt G G' x) (hpos : (G x).PosDef) :
    HasFDerivAt (fun y => Real.sqrt (G y).det)
      ((Real.sqrt (G x).det / 2) • (inverseTrace (G x)).comp G') x := by
  simpa only [ContinuousLinearMap.smul_comp] using!
    (hasFDerivAt_sqrt_det (G x) hpos).comp x hG

/-- Evaluation of the actual Fréchet derivative, without a supplied density
or derivative profile and without changing the domain or matrix norm. -/
theorem fderiv_sqrt_det_apply (G : E → Matrix ι ι ℝ) (x v : E)
    (hG : DifferentiableAt ℝ G x) (hpos : (G x).PosDef) :
    fderiv ℝ (fun y => Real.sqrt (G y).det) x v =
      (Real.sqrt (G x).det / 2) *
        Matrix.trace ((G x)⁻¹ * (fderiv ℝ G x v)) := by
  rw [(hasFDerivAt_sqrt_det_comp G (fderiv ℝ G x) x hG.hasFDerivAt hpos).fderiv]
  rfl

end NumStability.Analysis.InnerProductSpace.MetricDensityDerivative
