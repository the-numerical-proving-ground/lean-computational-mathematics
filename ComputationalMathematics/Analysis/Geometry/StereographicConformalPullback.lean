import ComputationalMathematics.Analysis.Geometry.StereographicConformalFactor
import ComputationalMathematics.Analysis.InnerProductSpace.PullbackInner

/-!
# Actual conformal derivatives through the original coordinate map

The source normed space is arbitrary. In particular, a finite coordinate
space retains its existing Pi norm. The second derivative is the negative
ambient inner product evaluated after the actual continuous linear map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff InnerProductSpace
namespace NumStability.Analysis.Geometry.StereographicConformalPullback
open StereographicConformalFactor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The stereographic conformal factor pulled back along `A`: `factor` evaluated at `A x`. -/
def pulledFactor (A : F →L[ℝ] E) (x : F) : ℝ := factor (A x)

/-- The derivative of `pulledFactor A` at `x`: the derivative of `factor` at `A x` composed
with `A`. -/
def pulledDerivative (A : F →L[ℝ] E) (x : F) : F →L[ℝ] ℝ :=
  (firstDerivative (A x)).comp A

theorem contDiff_pulledFactor (A : F →L[ℝ] E) :
    ContDiff ℝ ∞ (pulledFactor A) := contDiff_factor.comp A.contDiff

theorem hasFDerivAt_pulledFactor (A : F →L[ℝ] E) (x : F) :
    HasFDerivAt (pulledFactor A) (pulledDerivative A x) x :=
  (hasFDerivAt_factor (A x)).comp x A.hasFDerivAt

theorem fderiv_pulledFactor (A : F →L[ℝ] E) (x : F) :
    fderiv ℝ (pulledFactor A) x = pulledDerivative A x :=
  (hasFDerivAt_pulledFactor A x).fderiv

theorem pulledFactor_zero (A : F →L[ℝ] E) : pulledFactor A 0 = 1 := by
  simpa only [pulledFactor, map_zero] using (factor_zero (E := E))

theorem pulledDerivative_zero (A : F →L[ℝ] E) : pulledDerivative A 0 = 0 := by
  ext v
  change firstDerivative (A 0) (A v) = 0
  rw [map_zero, firstDerivative_zero]
  rfl

/-- The actual second derivative after the actual coordinate map; no inner
product structure is imposed on its original normed source space. -/
theorem hasFDerivAt_pulledDerivative_zero (A : F →L[ℝ] E) :
    HasFDerivAt (pulledDerivative A)
      (-NumStability.Analysis.InnerProductSpace.Pullback.innerForm A) (0 : F) := by
  let P : (E →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ F E ℝ).flip A
  have hq : HasFDerivAt (firstDerivative (E := E)) (-innerSL ℝ) (A 0) := by
    simpa only [map_zero] using (hasFDerivAt_firstDerivative_zero (E := E))
  have hcomp := hq.comp (0 : F) A.hasFDerivAt
  have hfinal := P.hasFDerivAt.comp (0 : F) hcomp
  convert! hfinal using 1

theorem fderiv2_pulledFactor_zero (A : F →L[ℝ] E) :
    fderiv ℝ (fderiv ℝ (pulledFactor A)) (0 : F) =
      -NumStability.Analysis.InnerProductSpace.Pullback.innerForm A := by
  have heq : fderiv ℝ (pulledFactor A) = pulledDerivative A :=
    funext (fderiv_pulledFactor A)
  rw [heq]
  exact (hasFDerivAt_pulledDerivative_zero A).fderiv

theorem fderiv2_pulledFactor_zero_apply (A : F →L[ℝ] E) (u v : F) :
    fderiv ℝ (fderiv ℝ (pulledFactor A)) (0 : F) u v = -inner ℝ (A u) (A v) := by
  rw [fderiv2_pulledFactor_zero]
  rfl

end NumStability.Analysis.Geometry.StereographicConformalPullback
