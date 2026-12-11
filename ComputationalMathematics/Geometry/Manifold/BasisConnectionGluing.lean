import ComputationalMathematics.Geometry.Manifold.BasisConnectionLaws
import ComputationalMathematics.Analysis.Geometry.IntrinsicKoszul

/-!
# Actual overlap, basis independence and global assembly in the original model

The actual metric and built-in torsion laws discharge intrinsic Koszul
uniqueness for two arbitrary finite model bases and two actual charts. Actual
locally differentiable lifted constant fields supply every required point
probe; no global frame or field-extension profile is assumed. The original
model E, actual charted-space and tangent norm remain unchanged. The assembled
operator is independent of finite basis and chart on the actual differentiable
field germs, and preserves globally smooth actual sections. Empty bases and
different finite indexing types are allowed. Bundled module/Leibniz laws and
the canonical arbitrary-model smooth-connection record are subsequent work.
-/
noncomputable section
set_option autoImplicit false
open Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.BasisConnectionGluing

open ChartGramTransition ChartTangentFieldTransport BasisChartCovariantDerivative BasisConnectionLaws
open NumStability.Analysis.Geometry.IntrinsicKoszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- An actual locally smooth section realizes every actual tangent value.
This uses the original chart inverse and no finite-coordinate extension axiom. -/
theorem exists_differentiable_section_value (a p : M) (hp : p ∈ (chartAt E a).source) (v : E) :
    ∃ W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q,
      MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
        (fun q => TotalSpace.mk' E q (W q)) p ∧ W p = v := by
  let W := chartLift (E := E) a (fun _ => chartReadout (E := E) a p v)
  have hW := chartLift_contMDiffOn (E := E) a (fun _ => chartReadout (E := E) a p v) contDiffOn_const
  refine ⟨W, ((hW p hp).contMDiffAt ((chartAt E a).open_source.mem_nhds hp)).mdifferentiableAt
    (by simp), ?_⟩
  exact inverseChartDerivative_chartReadout a p hp v

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
private def pointMetricBilinear (p : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- The actual local operators for ANY two genuine finite bases and actual
overlapping charts agree, by actual metric/torsion laws and local probes. -/
theorem basisChartCovariantDerivative_eq_on_overlap
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : Module.Basis ι ℝ E) (f : Module.Basis κ ℝ E) (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (U q)) p)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p) :
    basisChartCovariantDerivative g e a U W p = basisChartCovariantDerivative g f b U W p := by
  let S := {Z : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q //
    MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent (fun q => TotalSpace.mk' E q (Z q)) p}
  let eval : S → E := fun Z => Z.val p
  let C : S → S → E := fun Z T => basisChartCovariantDerivative g e a Z.val T.val p
  let D : S → S → E := fun Z T => basisChartCovariantDerivative g f b Z.val T.val p
  let B : S → S → E := fun Z T => VectorField.mlieBracket (𝓘(ℝ, E)) Z.val T.val p
  let d : S → S → S → ℝ := fun Z T R =>
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ)) (fun q => g.inner q (T.val q) (R.val q)) p : E →L[ℝ] ℝ) (Z.val p)
  have hCD : C = D := by
    apply eq_of_metric_compatible_torsion (pointMetricBilinear g p)
      (fun v w => g.symm p v w) (fun v hv => g.pos p v hv) eval C D B d
    · intro Z T R
      exact basisChartCovariantDerivative_metric_compatible g e a p ha Z.val T.val R.val T.property R.property
    · intro Z T R
      exact basisChartCovariantDerivative_metric_compatible g f b p hb Z.val T.val R.val T.property R.property
    · intro Z T
      exact basisChartCovariantDerivative_torsion g e a p ha Z.val T.val Z.property T.property
    · intro Z T
      exact basisChartCovariantDerivative_torsion g f b p hb Z.val T.val Z.property T.property
    · intro Z T
      obtain ⟨R, hR, hRp⟩ := exists_differentiable_section_value a p ha (C Z T - D Z T)
      exact ⟨⟨R, hR⟩, hRp⟩
  exact congrArg (fun Q : S → S → E => Q ⟨U, hU⟩ ⟨W, hW⟩) hCD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual metric-derived raw operator on the original tangent bundle,
using any supplied genuine finite model basis and existing centered charts. -/
def basisGlobalCovariantDerivative (e : Module.Basis ι ℝ E)
    (U W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p :=
  fun p => basisChartCovariantDerivative g e p U W p

set_option backward.isDefEq.respectTransparency false in
/-- Every actual chart and every genuine finite model basis express the
same assembled operator on actual differentiable section germs. -/
theorem basisGlobalCovariantDerivative_eq_chart
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis ι ℝ E) (f : Module.Basis κ ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (U q)) p)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p) :
    basisGlobalCovariantDerivative g e U W p = basisChartCovariantDerivative g f a U W p :=
  basisChartCovariantDerivative_eq_on_overlap g e f p a p (mem_chart_source E p) hp U W hU hW

set_option backward.isDefEq.respectTransparency false in
/-- The assembled actual operator is independent of the genuine finite
basis, with different finite indexing types allowed. -/
theorem basisGlobalCovariantDerivative_eq_basis
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis ι ℝ E) (f : Module.Basis κ ℝ E) (p : M)
    (U W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q)
    (hU : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (U q)) p)
    (hW : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent
      (fun q => TotalSpace.mk' E q (W q)) p) :
    basisGlobalCovariantDerivative g e U W p = basisGlobalCovariantDerivative g f U W p :=
  basisChartCovariantDerivative_eq_on_overlap g e f p p p
    (mem_chart_source E p) (mem_chart_source E p) U W hU hW

set_option backward.isDefEq.respectTransparency false in
/-- Actual globally smooth tangent inputs give actual globally smooth output
in the original arbitrary finite model, proved by genuine overlap equality. -/
theorem basisGlobalCovariantDerivative_contMDiff (e : Module.Basis ι ℝ E)
    (U W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hU : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun p => TotalSpace.mk' E p (U p)))
    (hW : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun p => TotalSpace.mk' E p (W p))) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (basisGlobalCovariantDerivative g e U W p)) := by
  intro p
  have hlocal := basisChartCovariantDerivative_contMDiffOn g e p U W hU.contMDiffOn hW.contMDiffOn
  have hglobal : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun q => TotalSpace.mk' E q (basisGlobalCovariantDerivative g e U W q)) (chartAt E p).source := by
    apply hlocal.congr
    intro q hq
    exact congrArg (fun v : TangentSpace (𝓘(ℝ, E)) q => TotalSpace.mk' E q v)
      (basisGlobalCovariantDerivative_eq_chart g e e p q hq U W
        ((hU q).mdifferentiableAt (by simp)) ((hW q).mdifferentiableAt (by simp)))
  exact (hglobal p (mem_chart_source E p)).contMDiffAt
    ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))

end NumStability.Geometry.Manifold.BasisConnectionGluing
