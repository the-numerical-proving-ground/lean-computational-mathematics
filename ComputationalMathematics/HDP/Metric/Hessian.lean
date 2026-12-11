import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Coordinate derivatives and local Hessians

Directional derivatives along affine lines agree with the actual Fréchet
derivative. If the function is differentiable near a point and its derivative
map is differentiable there, iterated directional derivatives agree with that
actual second derivative, whose coordinate matrix is symmetric. No continuity
of second derivatives or finite-dimensional assumption is needed.
-/

noncomputable section
open Filter Topology
namespace NumStability.HDP.Metric.Hessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The point `x + t • v` of the line through `x` in direction `v`. -/
def line (x v : E) (t : ℝ) : E := x + t • v
/-- The directional derivative of `U` at `x` in direction `v`. -/
def directionalPartial (U : E → ℝ) (v x : E) : ℝ :=
  deriv (fun t => U (line x v t)) 0

lemma line_hasDerivAt (x v : E) : HasDerivAt (line x v) v 0 := by
  change HasDerivAt (fun t => x + t • v) v 0
  simpa only [zero_add, one_smul] using!
    (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)

lemma first_directional_hasDerivAt (U : E → ℝ) (v x : E)
    (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (fun t => U (line x v t)) (fderiv ℝ U x v) 0 := by
  have h := hU.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_hasDerivAt x v)
    (by simp [line])
  exact h

lemma directionalPartial_eq (U : E → ℝ) (v x : E)
    (hU : DifferentiableAt ℝ U x) :
    directionalPartial U v x = fderiv ℝ U x v :=
  (first_directional_hasDerivAt U v x hU).deriv

lemma second_directional_hasDerivAt (U : E → ℝ) (v w x : E)
    (hU : ∀ᶠ y in nhds x, DifferentiableAt ℝ U y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ U) x) :
    HasDerivAt (fun t => directionalPartial U w (line x v t))
      (fderiv ℝ (fderiv ℝ U) x v w) 0 := by
  have hd : HasDerivAt (fun t => fderiv ℝ U (line x v t))
      (fderiv ℝ (fderiv ℝ U) x v) 0 := by
    exact h₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_hasDerivAt x v)
      (by simp [line])
  have happ := hd.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have ht : Tendsto (line x v) (nhds (0 : ℝ)) (nhds x) := by
    simpa [line] using (line_hasDerivAt x v).continuousAt.tendsto
  have heq : (fun t => directionalPartial U w (line x v t)) =ᶠ[nhds 0]
      (fun t => fderiv ℝ U (line x v t) w) := by
    filter_upwards [ht.eventually hU] with t ht
    exact directionalPartial_eq U w _ ht
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  simpa using happ

/-- Matrix of the actual second Fréchet derivative in a coordinate family. -/
def secondDerivativeMatrix {ι : Type*} (U : E → ℝ) (x : E) (v : ι → E) :
    Matrix ι ι ℝ := fun i j => fderiv ℝ (fderiv ℝ U) x (v i) (v j)

/-- Local twice differentiability suffices; continuity of second derivatives is unnecessary. -/
theorem secondDerivativeMatrix_isSymm {ι : Type*} (U : E → ℝ) (x : E) (v : ι → E)
    (hU : ∀ᶠ y in nhds x, DifferentiableAt ℝ U y)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ U) x) :
    Matrix.IsSymm (secondDerivativeMatrix U x v) := by
  have hNear : ∀ᶠ y in nhds x, HasFDerivAt U (fderiv ℝ U y) y :=
    hU.mono fun y hy => hy.hasFDerivAt
  apply Matrix.ext
  intro i j
  exact second_derivative_symmetric_of_eventually_of_real hNear h₂.hasFDerivAt (v j) (v i)

end NumStability.HDP.Metric.Hessian
