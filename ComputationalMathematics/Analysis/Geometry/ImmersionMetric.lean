import ComputationalMathematics.Analysis.InnerProductSpace.PullbackInner
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The metric induced by a smooth immersion into an inner product space

The tangent form is the ambient inner product of the actual manifold
derivatives. Smoothness is proved in tangent bundle coordinates, retaining the
moving source trivialization. No norm or chart is replaced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold Topology
open Bundle ContinuousLinearMap Filter

namespace NumStability.Analysis.Geometry.ImmersionMetric

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Evaluate the ambient inner product after the actual differential. -/
def tangentInner (f : M → V) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  InnerProductSpace.Pullback.innerForm (E := E) (F := V)
    (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V)

omit [IsManifold I ∞ M] in
@[simp] theorem tangentInner_apply (f : M → V) (x : M)
    (v w : TangentSpace I x) :
    tangentInner (I := I) f x v w =
      @inner ℝ V _ ((mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) v)
        ((mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) w) := rfl

/-- The actual bilinear-form section is smooth; raw derivative values are
compared only after passing to the appropriate moving tangent coordinates. -/
theorem contMDiff_tangentInner {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (tangentInner (I := I) f x)) := by
  intro a
  rw [contMDiffAt_section_iff]
  have hD := (hf a).mfderiv_const (m := ∞) (by simp)
  have hs := (InnerProductSpace.Pullback.contDiff_innerForm (E := E) (F := V)).comp_contMDiffAt hD
  apply hs.congr_of_eventuallyEq
  filter_upwards [(chartAt H a).open_source.mem_nhds (mem_chart_source H a)] with x hx
  have hx' : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := hx
  ext v w
  rw [hom_trivializationAt_apply]
  change inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) a x a x
      (tangentInner (I := I) f x) v w = _
  rw [inCoordinates_apply_eq₂ hx' hx' (by simp)]
  simp [tangentInner, InnerProductSpace.Pullback.innerForm_apply,
    inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  rw [Trivialization.symmL_apply _ hx', Trivialization.symmL_apply _ hx']
  rfl

/-- Pull back the ambient metric along an actual smooth immersion. -/
def inducedMetric [FiniteDimensional ℝ E] (f : M → V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x)) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x) where
  inner := tangentInner (I := I) f
  symm _x := InnerProductSpace.Pullback.innerForm_symm (E := E) (F := V) _
  pos x := InnerProductSpace.Pullback.innerForm_pos (E := E) (F := V) _ (hinj x)
  isVonNBounded x := InnerProductSpace.Pullback.innerForm_unit_isVonNBounded (E := E) (F := V) _ (hinj x)
  contMDiff := contMDiff_tangentInner hf

@[simp] theorem inducedMetric_inner [FiniteDimensional ℝ E] (f : M → V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x))
    (x : M) (v w : TangentSpace I x) :
    (inducedMetric f hf hinj).inner x v w =
      @inner ℝ V _ ((mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) v)
        ((mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) w) := rfl

end NumStability.Analysis.Geometry.ImmersionMetric
