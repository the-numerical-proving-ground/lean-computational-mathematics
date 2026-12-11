import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianLaplacian
import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianCurvature
import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual original-model Hessian and third covariant commutation

The gradient and connection below are the actual metric-derived
original-model constructions. The Hessian is their literal
metric pairing. Its any-basis expression is the existing actual second
Fréchet derivative minus the actual metric-derived coefficient correction;
the genuine mixed-derivative theorem proves symmetry. Differentiating the
actual metric compatibility and using actual torsion proves the covariant
third-derivative commutator with actual curvature on the actual gradient.

This is a prerequisite for Bochner contraction, not a Bochner identity,
Gamma2 lower bound, heat construction or source-claim proof. There is no
caller connection/curvature/derivative profile, new tangent norm or altered
charted space. The original finite real model, including dimension zero,
is retained.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.FiniteModelCovariantHessian

open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateCovariantDerivative
open NumStability.Analysis.Geometry.CoordinateCovariantHessian
open FiniteModelRiemannianConnection FiniteModelRiemannianGradient
open FiniteModelRiemannianCurvature FiniteModelRiemannianLaplacian
open BasisChartCoordinates BasisChartDifferentialTransport BasisConnectionLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The existing actual gradient, bundled by its proved smoothness. -/
def gradientField (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    SmoothTangentField (𝓘(ℝ, E)) M where
  toFun := globalGradient g f
  contMDiff_toFun := globalGradient_contMDiff g f f.contMDiff

@[simp] theorem gradientField_apply
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    gradientField g f p = globalGradient g f p := rfl

/-- Actual covariant Hessian evaluated on genuine smooth tangent fields. -/
def hessian (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) : ℝ :=
  g.inner p ((riemannianConnection g).covDeriv U (gradientField g f) p) (V p)

/-- The actual first-direction derivative of the actual gradient, as an
endomorphism of the original model. No extension is chosen by the caller. -/
def hessianEndomorphism (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    E →ₗ[ℝ] E :=
  FiniteModelRiemannianDivergence.globalEndomorphism g (globalGradient g f) p

/-- Raising/lowering uses the actual metric bilinear form on the original
model, not an installed tangent norm. This is a literal pointwise tensor. -/
def hessianLinearMap (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    E →ₗ[ℝ] E →L[ℝ] ℝ :=
  (g.inner p).toLinearMap.comp (hessianEndomorphism g f p)

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise tensor and the actual smooth-field Hessian agree on the
fields' actual values, deriving extension independence from the actual
direction endomorphism instead of assuming it. -/
theorem hessianLinearMap_on_fields
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessianLinearMap g f p (U p) (V p) = hessian g f U V p := by
  change g.inner p
    (FiniteModelRiemannianDivergence.globalEndomorphism g (globalGradient g f) p (U p))
    (V p) = _
  rw [FiniteModelRiemannianDivergence.globalEndomorphism_apply]
  rfl

/-- The actual Hessian direction endomorphism has trace equal to the
existing actual div-grad Laplacian; this is an identity of constructions. -/
theorem trace_hessianEndomorphism
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    LinearMap.trace ℝ E (hessianEndomorphism g f p) = globalLaplacian g f p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- This actual Hessian pairing is smooth as a scalar function, using the
genuine moving tangent-bundle bilinear section application. -/
theorem hessian_contMDiff (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V : SmoothTangentField (𝓘(ℝ, E)) M) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (hessian g f U V) := by
  intro p
  have h := (g.contMDiff p).clm_bundle_apply₂
    (((riemannianConnection g).covDeriv U (gradientField g f)).contMDiff p)
    (V.contMDiff p)
  simp only [contMDiffAt_totalSpace_iff] at h
  exact h.2

set_option backward.isDefEq.respectTransparency false in
/-- Actual differentiated metric duality gives the scalar second directional
derivative with the actual connection correction. -/
theorem hessian_eq_directional (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessian g f U V p =
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ)
        (fun q => id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f q : E →L[ℝ] ℝ) (V q))) p :
          E →L[ℝ] ℝ) (U p)) -
        id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ)
          ((riemannianConnection g).covDeriv U V p)) := by
  have hdual : (fun q => g.inner q (gradientField g f q) (V q)) =
      (fun q => id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f q : E →L[ℝ] ℝ) (V q))) := by
    funext q
    exact globalGradient_pairing g f q ((f.contMDiff q).mdifferentiableAt (by simp)) (V q)
  have hc := riemannianConnection_metric_compatible g U (gradientField g f) V p
  rw [hdual] at hc
  have hlast := globalGradient_pairing g f p
    ((f.contMDiff p).mdifferentiableAt (by simp)) ((riemannianConnection g).covDeriv U V p)
  change g.inner p (gradientField g f p) ((riemannianConnection g).covDeriv U V p) = _ at hlast
  change _ = hessian g f U V p + _ at hc
  rw [hlast] at hc
  exact (eq_sub_iff_add_eq).mpr hc.symm

section Basis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [DecidableEq ι] in
private theorem coordinateFunction_smooth
    (e : Module.Basis ι ℝ E) (a : M)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    ContDiffOn ℝ ∞ (basisCoordinateFunction e a f) (basisChartTarget e a) := by
  have hinv : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞
      (basisInverseChart e a) (basisChartTarget e a) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp
      e.equivFunL.symm.contDiff.contMDiff.contMDiffOn (fun z hz => hz)
  exact (f.contMDiff.contMDiffOn.comp hinv
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

set_option backward.isDefEq.respectTransparency false in
/-- Every original finite basis/chart computes the actual Hessian using
the genuine second derivative and genuine Koszul coefficient, not a chart
Hessian or selected-coordinate derivative hypothesis. -/
theorem hessian_eq_coordinate (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V : SmoothTangentField (𝓘(ℝ, E)) M) :
    hessian g f U V p =
      covariantHessian (basisCoordinateMetric g e a) (basisCoordinateFunction e a f)
        (e.equivFunL ((chartAt E a) p)) (basisReadout e a p (U p))
          (basisReadout e a p (V p)) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hgrad : basisCoordinateField e a (gradientField g f) =ᶠ[
      𝓝 (e.equivFunL ((chartAt E a) p))]
      NumStability.Analysis.Geometry.CoordinateMetricGradient.metricGradient
        (basisCoordinateMetric g e a) (basisCoordinateFunction e a f) := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    exact basisCoordinateField_globalGradient g e a f f.contMDiff z hz
  rw [covariantHessian_eq_gradient_pairing (basisCoordinateMetric g e a)
    (basisCoordinateFunction e a f) (basisChartTarget e a) (basisChartTarget_isOpen e a)
    (basisCoordinateMetric_contDiffOn g e a) (coordinateFunction_smooth e a f)
    (basisCoordinateMetric_posDef g e a) _ hz]
  rw [hessian, metric_pairing_basisCoordinates g e a p hp,
    riemannianConnection_basisReadout g e a p hp]
  simp only [covariantDerivative, hgrad.fderiv_eq, hgrad.eq_of_nhds,
    basisCoordinateField_at_chart e a p hp U]

end Basis

set_option backward.isDefEq.respectTransparency false in
/-- Symmetry of the actual original-model Hessian follows from actual
mixed derivative symmetry and the actual torsion-free coefficient. -/
theorem hessian_symmetric (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessian g f U V p = hessian g f V U p := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  let z := e.equivFunL ((chartAt E p) p)
  have hz : z ∈ basisChartTarget e p := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  have hopen := basisChartTarget_isOpen e p
  have hf := coordinateFunction_smooth e p f
  have hG := basisCoordinateMetric_contDiffOn g e p
  have hGdiff : DifferentiableAt ℝ (basisCoordinateMetric g e p) z :=
    ((hG z hz).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hsym : ∀ᶠ q in 𝓝 z, (basisCoordinateMetric g e p q).IsSymm := by
    filter_upwards [hopen.mem_nhds hz] with q hq
    apply Matrix.IsSymm.ext
    intro i j
    simpa only [star_trivial] using (basisCoordinateMetric_posDef g e p q hq).isHermitian.apply i j
  have hfd : ∀ᶠ q in 𝓝 z, DifferentiableAt ℝ (basisCoordinateFunction e p f) q := by
    filter_upwards [hopen.mem_nhds hz] with q hq
    exact ((hf q hq).contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ (basisCoordinateFunction e p f))
      (basisChartTarget e p) := hf.fderiv_of_isOpen hopen (by simp)
  have hsecond : DifferentiableAt ℝ (fderiv ℝ (basisCoordinateFunction e p f)) z :=
    ((hdf z hz).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  rw [hessian_eq_coordinate g e p p hp, hessian_eq_coordinate g e p p hp]
  exact covariantHessian_symmetric (basisCoordinateMetric g e p)
    (basisCoordinateFunction e p f) z hGdiff hsym hfd hsecond _ _

set_option backward.isDefEq.respectTransparency false in
/-- First-field additivity is derived from the actual connection. -/
theorem hessian_add_left (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessian g f (U + V) W p = hessian g f U W p + hessian g f V W p := by
  simp only [hessian, (riemannianConnection g).add_left, ContMDiffSection.coe_add, Pi.add_apply,
    map_add, add_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Second-field additivity is literal metric bilinearity. -/
theorem hessian_add_right (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessian g f U (V + W) p = hessian g f U V p + hessian g f U W p := by
  simp only [hessian, ContMDiffSection.coe_add, Pi.add_apply, map_add]

/-- Literal covariant derivative of the actual Hessian along actual smooth
fields. Both differentiated-field corrections are included. -/
def hessianDerivative (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) : ℝ :=
  id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (hessian g f V W) p : E →L[ℝ] ℝ) (U p)) -
    hessian g f ((riemannianConnection g).covDeriv U V) W p -
      hessian g f V ((riemannianConnection g).covDeriv U W) p

set_option backward.isDefEq.respectTransparency false in
/-- Actual compatibility cancels the differentiated final field and gives
the genuine iterated-connection expression for the third covariant derivative. -/
theorem hessianDerivative_eq_connection
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessianDerivative g f U V W p =
      g.inner p ((riemannianConnection g).covDeriv U
        ((riemannianConnection g).covDeriv V (gradientField g f)) p) (W p) -
        g.inner p ((riemannianConnection g).covDeriv
          ((riemannianConnection g).covDeriv U V) (gradientField g f) p) (W p) := by
  have hc := riemannianConnection_metric_compatible g U
    ((riemannianConnection g).covDeriv V (gradientField g f)) W p
  change id (α := ℝ)
    ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (hessian g f V W) p : E →L[ℝ] ℝ) (U p)) = _ at hc
  unfold hessianDerivative
  rw [hc]
  dsimp only [hessian]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Symmetry in the two Hessian fields survives its genuine covariant
derivative; equality of the actual scalar functions transports the derivative. -/
theorem hessianDerivative_symmetric
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessianDerivative g f U V W p = hessianDerivative g f U W V p := by
  have hfun : hessian g f V W = hessian g f W V :=
    funext (fun q => hessian_symmetric g f V W q)
  unfold hessianDerivative
  rw [hfun, hessian_symmetric g f ((riemannianConnection g).covDeriv U V) W,
    hessian_symmetric g f V ((riemannianConnection g).covDeriv U W)]
  ring

omit [FiniteDimensional ℝ E] in
private theorem connection_sub_left (C : SmoothConnection (𝓘(ℝ, E)) M)
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) :
    C.covDeriv (U - V) W = C.covDeriv U W - C.covDeriv V W := by
  apply (eq_sub_iff_add_eq).mpr
  simpa only [sub_add_cancel] using (C.add_left (U - V) V W).symm

set_option backward.isDefEq.respectTransparency false in
/-- The true third-derivative commutation law: actual curvature of the
actual canonical metric connection acts on the actual gradient. This is not
an assumed Ricci commutation or Bochner profile. -/
theorem hessianDerivative_commutator
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (U V W : SmoothTangentField (𝓘(ℝ, E)) M) (p : M) :
    hessianDerivative g f U V W p - hessianDerivative g f V U W p =
      g.inner p (riemannianCurvature g U V (gradientField g f) p) (W p) := by
  have htor : (riemannianConnection g).covDeriv U V -
      (riemannianConnection g).covDeriv V U =
        SmoothConnectionCurvature.bracket (𝓘(ℝ, E)) M U V := by
    apply ContMDiffSection.ext
    intro q
    exact riemannianConnection_torsion g U V q
  have hlin := congrArg
    (fun T : SmoothTangentField (𝓘(ℝ, E)) M =>
      (riemannianConnection g).covDeriv T (gradientField g f) p) htor
  change (riemannianConnection g).covDeriv
      ((riemannianConnection g).covDeriv U V - (riemannianConnection g).covDeriv V U)
      (gradientField g f) p =
    (riemannianConnection g).covDeriv
      (SmoothConnectionCurvature.bracket (𝓘(ℝ, E)) M U V) (gradientField g f) p at hlin
  rw [connection_sub_left] at hlin
  change (riemannianConnection g).covDeriv
      ((riemannianConnection g).covDeriv U V) (gradientField g f) p -
    (riemannianConnection g).covDeriv
      ((riemannianConnection g).covDeriv V U) (gradientField g f) p = _ at hlin
  have hpair := congrArg (fun v : E => g.inner p v (W p)) hlin
  simp only [map_sub, sub_apply] at hpair
  rw [hessianDerivative_eq_connection, hessianDerivative_eq_connection,
    riemannianCurvature_apply]
  simp only [map_sub, sub_apply]
  linarith


end NumStability.Geometry.Manifold.FiniteModelCovariantHessian
