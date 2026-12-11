import ComputationalMathematics.Analysis.Geometry.CoordinateKoszul
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed

/-!
# The actual coordinate metric derivative supplies the Koszul tensor

The tensor is defined from the ACTUAL Frechet
derivative of a matrix family. Matrix symmetry near a point is differentiated
through the actual transpose linear equivalence, and yields tensor symmetry.
Consequently the actual algebraic Koszul construction applies to this actual
derivative, without a caller-supplied tensor/coefficient/connection profile.
Smooth output fields, chart transformations and a global manifold connection
remain later obligations. Every finite index type, including empty, is allowed.
The standard pinned elementwise matrix normed-space scope is used for matrix
derivatives. No norm data or global instance is redefined.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateMetricDerivative

open CoordinateKoszul

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual derivative of the matrix metric, viewed as a trilinear form. -/
def metricDerivative (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p : CoordinateVector ι) : MetricDerivative ι :=
  (Matrix.toBilin' : Matrix ι ι ℝ ≃ₗ[ℝ] LinearMap.BilinForm ℝ (CoordinateVector ι)).toLinearMap.comp
    (fderiv ℝ G p).toLinearMap

theorem metricDerivative_apply (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p u v w : CoordinateVector ι) :
    metricDerivative G p u v w = v ⬝ᵥ ((fderiv ℝ G p u) *ᵥ w) := by
  change Matrix.toBilin' (fderiv ℝ G p u) v w = _
  exact Matrix.toBilin'_apply' _ _ _

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
/-- Actual local symmetry of a differentiable matrix family forces actual
symmetry of every directional derivative matrix. -/
theorem derivative_isSymm (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p : CoordinateVector ι) (hG : DifferentiableAt ℝ G p)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) (u : CoordinateVector ι) :
    (fderiv ℝ G p u).IsSymm := by
  let τ : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have heq : (τ ∘ G) =ᶠ[𝓝 p] G := by
    filter_upwards [hS] with q hq
    change (G q).transpose = G q
    exact hq.eq
  have hτ : HasFDerivAt (τ : Matrix ι ι ℝ → Matrix ι ι ℝ) τ (G p) :=
    τ.hasFDerivAt (x := G p)
  have hc : HasFDerivAt (τ ∘ G) (τ.comp (fderiv ℝ G p)) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := CoordinateVector ι)
      (F := Matrix ι ι ℝ) (G := Matrix ι ι ℝ)
      (f := G) (f' := fderiv ℝ G p) (g := (τ : Matrix ι ι ℝ → Matrix ι ι ℝ))
      (g' := τ) p hτ hG.hasFDerivAt
  have hd : τ.comp (fderiv ℝ G p) = fderiv ℝ G p :=
    (hc.congr_of_eventuallyEq heq.symm).unique hG.hasFDerivAt
  have hv := congrArg (fun D : CoordinateVector ι →L[ℝ] Matrix ι ι ℝ => D u) hd
  change (fderiv ℝ G p u).transpose = fderiv ℝ G p u at hv
  exact hv

/-- Last-slot symmetry is a conclusion about the ACTUAL derivative tensor. -/
theorem metricDerivative_symm (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p : CoordinateVector ι) (hG : DifferentiableAt ℝ G p)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) (u v w : CoordinateVector ι) :
    metricDerivative G p u v w = metricDerivative G p u w v := by
  have ht := (derivative_isSymm G p hG hS u).eq
  rw [metricDerivative_apply, metricDerivative_apply,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht]
  exact dotProduct_comm _ _

/-- A genuinely positive-definite family on an actual open neighborhood
discharges local symmetry of its actual derivative. -/
theorem metricDerivative_symm_of_posDef_on (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hpos : ∀ q ∈ S, (G q).PosDef)
    (p : CoordinateVector ι) (hp : p ∈ S) (hG : DifferentiableAt ℝ G p)
    (u v w : CoordinateVector ι) :
    metricDerivative G p u v w = metricDerivative G p u w v := by
  apply metricDerivative_symm G p hG ?_ u v w
  filter_upwards [hS.mem_nhds hp] with q hq
  apply Matrix.IsSymm.ext
  intro i j
  simpa only [star_trivial] using (hpos q hq).isHermitian.apply i j

/-- The actual coefficient is now built from the actual metric derivative. -/
def coordinateCoefficient (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p : CoordinateVector ι) :
    CoordinateVector ι →ₗ[ℝ] CoordinateVector ι →ₗ[ℝ] CoordinateVector ι :=
  koszulBilinear (G p) (metricDerivative G p)

theorem coordinateCoefficient_symmetric (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p : CoordinateVector ι) (hG : DifferentiableAt ℝ G p)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) (u v : CoordinateVector ι) :
    coordinateCoefficient G p u v = coordinateCoefficient G p v u :=
  koszulGamma_symmetric (G p) (metricDerivative G p) (metricDerivative_symm G p hG hS) u v

/-- Literal Koszul pairing for the actual coordinate metric derivative. -/
theorem coordinateCoefficient_koszul (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p : CoordinateVector ι) (hp : (G p).PosDef) (u v w : CoordinateVector ι) :
    2 * (coordinateCoefficient G p u v ⬝ᵥ (G p *ᵥ w)) =
      metricDerivative G p u v w + metricDerivative G p v u w - metricDerivative G p w u v :=
  koszul_identity (G p) hp (metricDerivative G p) u v w

/-- Actual constant-field metric compatibility, with ACTUAL metric derivative
on the right; smooth-field and manifold conclusions are not inferred here. -/
theorem coordinateCoefficient_metric_compatibility (G : CoordinateVector ι → Matrix ι ι ℝ)
    (p : CoordinateVector ι) (hp : (G p).PosDef) (hG : DifferentiableAt ℝ G p)
    (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm) (u v w : CoordinateVector ι) :
    coordinateCoefficient G p u v ⬝ᵥ (G p *ᵥ w) +
      v ⬝ᵥ (G p *ᵥ coordinateCoefficient G p u w) = metricDerivative G p u v w :=
  koszul_metric_compatibility (G p) hp (metricDerivative G p)
    (metricDerivative_symm G p hG hS) u v w

end NumStability.Analysis.Geometry.CoordinateMetricDerivative
