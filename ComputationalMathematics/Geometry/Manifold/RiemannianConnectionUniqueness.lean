import ComputationalMathematics.Geometry.Manifold.ChartTangentFieldTransport
import ComputationalMathematics.Analysis.Geometry.ConnectionUniqueness
import ComputationalMathematics.Analysis.Geometry.IntrinsicKoszul
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Actual smooth point probes and uniqueness of metric connections

A genuine manifold bump function times an actual lifted
constant coordinate field gives a global smooth tangent section with any
prescribed point value. The pinned support-localization theorem proves its
global smoothness; no field extension or global frame is assumed. These
actual probes discharge intrinsic Koszul uniqueness for two genuine global
smooth connections with the actual metric and built-in torsion laws.
The model may be an arbitrary finite-dimensional real normed space, including
dimension zero. This proves uniqueness conditional on two existing actual
connections; it does not construct an arbitrary-model connection or replace
the still separate finite-model existence transport.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff
namespace NumStability.Geometry.Manifold.RiemannianConnectionUniqueness

open ChartGramTransition ChartTangentFieldTransport
open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.IntrinsicKoszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual tangent value has a genuine globally smooth section probe,
constructed using an actual local chart and a genuine smooth bump function. -/
theorem exists_smoothTangentField_value (p : M) (v : E) :
    ∃ W : SmoothTangentField (𝓘(ℝ, E)) M, W p = v := by
  let φ : SmoothBumpFunction (𝓘(ℝ, E)) p := Classical.choice inferInstance
  let Z := chartLift (E := E) p (fun _ => chartReadout (E := E) p p v)
  have hZ := chartLift_contMDiffOn (E := E) p
    (fun _ => chartReadout (E := E) p p v) contDiffOn_const
  have hglobal : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun q => TotalSpace.mk' E q (φ q • Z q)) :=
    φ.contMDiff.contMDiffOn.smul_section_of_tsupport
      (chartAt E p).open_source φ.tsupport_subset_chartAt_source hZ
  let W : SmoothTangentField (𝓘(ℝ, E)) M :=
    { toFun := fun q => φ q • Z q, contMDiff_toFun := hglobal }
  refine ⟨W, ?_⟩
  change φ p • inverseChartDerivative (E := E) p p (chartReadout (E := E) p p v) = v
  rw [φ.eq_one, one_smul, inverseChartDerivative_chartReadout p p (mem_chart_source E p)]

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
private def pointMetricBilinear (p : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- Two actual bundled smooth connections with genuine compatibility with
the same actual metric and zero built-in torsion agree. Actual bump-based
point probes discharge the evaluation obligation rather than assuming it. -/
theorem smoothConnection_eq_of_metric_torsion
    (C D : SmoothConnection (𝓘(ℝ, E)) M)
    (hCmetric : ∀ (U W Z : SmoothTangentField (𝓘(ℝ, E)) M) (p : M),
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (W q) (Z q)) p : E →L[ℝ] ℝ) (U p) =
        g.inner p (C.covDeriv U W p) (Z p) + g.inner p (W p) (C.covDeriv U Z p))
    (hDmetric : ∀ (U W Z : SmoothTangentField (𝓘(ℝ, E)) M) (p : M),
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (W q) (Z q)) p : E →L[ℝ] ℝ) (U p) =
        g.inner p (D.covDeriv U W p) (Z p) + g.inner p (W p) (D.covDeriv U Z p))
    (hCtorsion : ∀ (U W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M),
      C.covDeriv U W p - C.covDeriv W U p = VectorField.mlieBracket (𝓘(ℝ, E)) U W p)
    (hDtorsion : ∀ (U W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M),
      D.covDeriv U W p - D.covDeriv W U p = VectorField.mlieBracket (𝓘(ℝ, E)) U W p) : C = D := by
  apply ConnectionUniqueness.smoothConnection_ext
  funext U W
  apply ContMDiffSection.ext
  intro p
  let S := SmoothTangentField (𝓘(ℝ, E)) M
  let e : S → E := fun Z => Z p
  let Cp : S → S → E := fun Z T => C.covDeriv Z T p
  let Dp : S → S → E := fun Z T => D.covDeriv Z T p
  let B : S → S → E := fun Z T => VectorField.mlieBracket (𝓘(ℝ, E)) Z T p
  let d : S → S → S → ℝ := fun Z T R =>
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (T q) (R q)) p : E →L[ℝ] ℝ) (Z p)
  have hCD : Cp = Dp := by
    apply eq_of_metric_compatible_torsion (pointMetricBilinear g p)
      (fun v w => g.symm p v w) (fun v hv => g.pos p v hv) e Cp Dp B d
    · intro Z T R
      exact hCmetric Z T R p
    · intro Z T R
      exact hDmetric Z T R p
    · intro Z T
      exact hCtorsion Z T p
    · intro Z T
      exact hDtorsion Z T p
    · intro Z T
      obtain ⟨R, hR⟩ := exists_smoothTangentField_value p (Cp Z T - Dp Z T)
      exact ⟨R, hR⟩
  exact congrArg (fun Q : S → S → E => Q U W) hCD

end NumStability.Geometry.Manifold.RiemannianConnectionUniqueness
