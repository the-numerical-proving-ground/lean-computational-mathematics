import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Smooth covariant derivatives on genuine tangent sections

The operation acts on Mathlib's actual
bundled smooth tangent sections. Smooth output is part of its codomain;
first-slot smooth-function linearity and second-slot Leibniz use actual scalar
manifold derivatives. This record states no metric, torsion, curvature or
uniqueness theorem and assumes no norm on an abstract tangent fiber.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace NumStability.Analysis.Geometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reuse Mathlib's genuine smooth sections of the actual tangent bundle. -/
abbrev SmoothTangentField :=
  ContMDiffSection I E ∞ (TangentSpace I : M → Type _)

/-- Multiplication by a bundled smooth scalar function, with no new global
scalar-action instance. -/
def smulFunction (a : ContMDiffMap I 𝓘(ℝ) M ℝ ∞) (W : SmoothTangentField I M) :
    SmoothTangentField I M where
  toFun x := a x • W x
  contMDiff_toFun := a.contMDiff.smul_section W.contMDiff

@[simp] theorem smulFunction_apply
    (a : ContMDiffMap I 𝓘(ℝ) M ℝ ∞) (W : SmoothTangentField I M) (x : M) :
    smulFunction I M a W x = a x • W x := rfl

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- A covariant derivative on bundled smooth tangent fields. The codomain
requires genuine smoothness, and the laws use the actual scalar derivative. -/
structure SmoothConnection where
  /-- The operation preserves actual smooth tangent sections. -/
  covDeriv : SmoothTangentField I M → SmoothTangentField I M → SmoothTangentField I M
  /-- Additivity in the first field. -/
  add_left (U V W : SmoothTangentField I M) :
    covDeriv (U + V) W = covDeriv U W + covDeriv V W
  /-- Smooth-function linearity in the first field. -/
  smul_left (a : ContMDiffMap I 𝓘(ℝ) M ℝ ∞) (V W : SmoothTangentField I M) :
    covDeriv (smulFunction I M a V) W = smulFunction I M a (covDeriv V W)
  /-- Additivity in the differentiated field. -/
  add_right (V W Z : SmoothTangentField I M) :
    covDeriv V (W + Z) = covDeriv V W + covDeriv V Z
  /-- Leibniz uses the actual manifold derivative of the scalar function. -/
  leibniz (a : ContMDiffMap I 𝓘(ℝ) M ℝ ∞) (V W : SmoothTangentField I M) (x : M) :
    covDeriv V (smulFunction I M a W) x =
      a x • covDeriv V W x +
        ((mfderiv I 𝓘(ℝ) (a : M → ℝ) x : E →L[ℝ] ℝ) (V x)) • W x

end NumStability.Analysis.Geometry
