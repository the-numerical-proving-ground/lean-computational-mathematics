import ComputationalMathematics.Analysis.Geometry.CoordinateMetricBochner
import ComputationalMathematics.Geometry.Manifold.FiniteModelHessianSquare
import ComputationalMathematics.Geometry.Manifold.FiniteModelRicciLowerCharacterization

/-!
# Actual original-model Bochner identity and Ricci Gamma2 bound

The checked coordinate identity and actual metric Hessian square supply the geometric parents.
Gamma is the actual metric gradient pairing and Gamma2 is the literal
expression for the existing actual L=divgrad. Genuine inverse-chart scalar
germs identify the actual energy and actual L in every original finite basis.
Actual direction endomorphism conjugacy identifies its square trace, and
the existing actual Ricci atlas theorem identifies the unaveraged curvature
trace. Thus the coordinate identity transfers to the original model.
No Bochner, Gamma2, desired derivative, curvature or semigroup profile is
assumed. The final bound uses the actual proved completed unit-Ricci constant,
including its separately labelled dimension-zero branch. Original E norms,
charted space and tangent structures are unchanged. No heat or concentration
theorem is asserted by this leaf.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelMetricBochner

open NumStability.Analysis.Geometry
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open BasisChartCoordinates BasisChartDifferentialTransport ChartGramTransition
open ChartTangentFieldTransport
open BasisConnectionLaws FiniteModelRiemannianGradient FiniteModelRiemannianDivergence
open FiniteModelRiemannianLaplacian FiniteModelCovariantHessian FiniteModelHessianSquare
open FiniteModelCurvatureTensor FiniteModelRicciContraction
open FiniteModelUnitTangentCompactness FiniteModelRicciLowerCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The actual gradient pairing for the given original-model metric. -/
def gamma (f h : M → ℝ) (p : M) : ℝ :=
  g.inner p (globalGradient g f p) (globalGradient g h p)

/-- Gamma2 of the existing actual original-model div-grad Laplacian. -/
def gamma2 (f : M → ℝ) (p : M) : ℝ :=
  (1 / 2 : ℝ) * globalLaplacian g (gamma g f f) p - gamma g f (globalLaplacian g f) p

set_option backward.isDefEq.respectTransparency false in
/-- The actual gradient pairing of two actual smooth inputs is smooth
as a scalar, via genuine moving tangent-bundle bilinear application. -/
theorem gamma_contMDiff
    (f h : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (gamma g f h) := by
  intro p
  have hg := (g.contMDiff p).clm_bundle_apply₂
    ((globalGradient_contMDiff g f f.contMDiff) p)
    ((globalGradient_contMDiff g h h.contMDiff) p)
  simp only [contMDiffAt_totalSpace_iff] at hg
  exact hg.2

section Basis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [DecidableEq ι] in
private theorem coordinateFunction_smooth (e : Module.Basis ι ℝ E) (a : M)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    ContDiffOn ℝ ∞ (basisCoordinateFunction e a f) (basisChartTarget e a) := by
  have hinv : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞
      (basisInverseChart e a) (basisChartTarget e a) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp
      e.equivFunL.symm.contDiff.contMDiff.contMDiffOn (fun z hz => hz)
  exact (f.contMDiff.contMDiffOn.comp hinv
    (fun z hz => (chartAt E a).map_target hz)).contDiffOn

set_option backward.isDefEq.respectTransparency false in
/-- Every genuine finite basis/chart computes the same actual gradient
pairing with its actual inverse-Gram coordinate gradients. -/
theorem gamma_eq_basisChart (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f h : M → ℝ)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p)
    (hh : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) h p) :
    gamma g f h p = CoordinateMetricBochner.metricGamma
      (basisCoordinateMetric g e a) (basisCoordinateFunction e a f) (basisCoordinateFunction e a h)
        (e.equivFunL ((chartAt E a) p)) := by
  rw [gamma, metric_pairing_basisCoordinates g e a p hp,
    globalGradient_basisReadout g e a p hp f hf,
    globalGradient_basisReadout g e a p hp h hh]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coordinateFunction_gamma (e : Module.Basis ι ℝ E) (a : M)
    (f h : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (z : ι → ℝ) (hz : z ∈ basisChartTarget e a) :
    basisCoordinateFunction e a (gamma g f h) z = CoordinateMetricBochner.metricGamma
      (basisCoordinateMetric g e a) (basisCoordinateFunction e a f) (basisCoordinateFunction e a h) z := by
  let q := basisInverseChart e a z
  have hq : q ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hcoord : e.equivFunL ((chartAt E a) q) = z := by
    change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z))) = z
    rw [(chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]
  change gamma g f h q = _
  rw [gamma_eq_basisChart g e a q hq f h
    ((f.contMDiff q).mdifferentiableAt (by simp))
    ((h.contMDiff q).mdifferentiableAt (by simp)), hcoord]

set_option backward.isDefEq.respectTransparency false in
private theorem coordinateFunction_laplacian (e : Module.Basis ι ℝ E) (a : M)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (z : ι → ℝ) (hz : z ∈ basisChartTarget e a) :
    basisCoordinateFunction e a (globalLaplacian g f) z =
      metricLaplacian (basisCoordinateMetric g e a) (basisCoordinateFunction e a f) z := by
  let q := basisInverseChart e a z
  have hq : q ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hcoord : e.equivFunL ((chartAt E a) q) = z := by
    change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z))) = z
    rw [(chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]
  change globalLaplacian g f q = _
  rw [globalLaplacian_eq_basisChart g e a q hq f f.contMDiff, hcoord]

set_option backward.isDefEq.respectTransparency false in
private theorem hessianEndomorphism_conj_coordinate (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    (basisTangentEquiv e a p hp : E ≃ₗ[ℝ] (ι → ℝ)).conj
      (hessianEndomorphism (E := E) g f p : E →ₗ[ℝ] E) =
      covariantEndomorphism (basisCoordinateMetric g e a)
        (metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f))
        (e.equivFunL ((chartAt E a) p)) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hfield : basisCoordinateField e a (globalGradient g f) =ᶠ[𝓝 (e.equivFunL ((chartAt E a) p))]
      metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f) := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    exact basisCoordinateField_globalGradient g e a f f.contMDiff z hz
  have hraw : (basisTangentEquiv e a p hp : E ≃ₗ[ℝ] (ι → ℝ)).conj
      (hessianEndomorphism (E := E) g f p : E →ₗ[ℝ] E) =
      covariantEndomorphism (basisCoordinateMetric g e a)
        (basisCoordinateField e a (globalGradient g f)) (e.equivFunL ((chartAt E a) p)) := by
    apply LinearMap.ext
    intro v
    change e.equivFunL (chartReadout (E := E) a p
      (globalEndomorphism g (globalGradient g f) p
        (inverseChartDerivative (E := E) a p (e.equivFunL.symm v)))) = _
    rw [globalEndomorphism_eq_basisChart g e a p hp (globalGradient g f)
      (((globalGradient_contMDiff g f f.contMDiff) p).mdifferentiableAt (by simp))]
    change e.equivFunL (chartReadout (E := E) a p
      (inverseChartDerivative (E := E) a p (e.equivFunL.symm
        (covariantEndomorphism (basisCoordinateMetric g e a)
          (basisCoordinateField e a (globalGradient g f)) (e.equivFunL ((chartAt E a) p))
            (e.equivFunL (chartReadout (E := E) a p
              (inverseChartDerivative (E := E) a p (e.equivFunL.symm v)))))))) = _
    rw [chartReadout_inverseChartDerivative a p hp, e.equivFunL.apply_symm_apply,
      chartReadout_inverseChartDerivative a p hp, e.equivFunL.apply_symm_apply]
  rw [hraw]
  unfold covariantEndomorphism
  rw [hfield.fderiv_eq, hfield.eq_of_nhds]

set_option backward.isDefEq.respectTransparency false in
/-- Actual tangent direction conjugacy transports the square trace, with
no tangent norm and no asserted orthonormal-coordinate derivative. -/
theorem hessianSquareTrace_eq_coordinate (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    hessianSquareTrace g f p = LinearMap.trace ℝ (ι → ℝ)
      (covariantEndomorphism (basisCoordinateMetric g e a)
        (metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f))
        (e.equivFunL ((chartAt E a) p)) *
       covariantEndomorphism (basisCoordinateMetric g e a)
        (metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f))
        (e.equivFunL ((chartAt E a) p))) := by
  let T : E ≃ₗ[ℝ] (ι → ℝ) := basisTangentEquiv e a p hp
  let H : E →ₗ[ℝ] E := hessianEndomorphism (E := E) g f p
  let C := covariantEndomorphism (basisCoordinateMetric g e a)
    (metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f))
      (e.equivFunL ((chartAt E a) p))
  have hconj : T.conj H = C := hessianEndomorphism_conj_coordinate g e a p hp f
  have hsq : T.conj (H * H) = C * C := by
    simpa only [Module.End.mul_eq_comp, hconj] using T.conj_comp H H
  calc
    hessianSquareTrace g f p = LinearMap.trace ℝ E (H * H) := rfl
    _ = LinearMap.trace ℝ (ι → ℝ) (T.conj (H * H)) := (LinearMap.trace_conj' (H * H) T).symm
    _ = _ := by rw [hsq]

end Basis

set_option backward.isDefEq.respectTransparency false in
private theorem localLaplacian_congr_germ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → ℝ) → Matrix ι ι ℝ) (F H : (ι → ℝ) → ℝ) (z : ι → ℝ)
    (h : F =ᶠ[𝓝 z] H) : metricLaplacian G F z = metricLaplacian G H z := by
  have hg : metricGradient G F =ᶠ[𝓝 z] metricGradient G H := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with q hq
    change (G q)⁻¹ *ᵥ (fun i => fderiv ℝ F q (Pi.single i 1)) =
      (G q)⁻¹ *ᵥ (fun i => fderiv ℝ H q (Pi.single i 1))
    rw [hq]
  unfold metricLaplacian covariantDivergence covariantEndomorphism
  rw [hg.fderiv_eq, hg.eq_of_nhds]

variable [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Full original-model Bochner identity for the actual div-grad Laplacian,
the actual Hessian square and the actual unaveraged tangent Ricci trace. -/
theorem bochner_identity
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    (1 / 2 : ℝ) * globalLaplacian g (gamma g f f) p =
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (globalLaplacian g f) p : E →L[ℝ] ℝ)
        (globalGradient g f p)) +
      ricci g p (globalGradient g f p) (globalGradient g f p) + hessianSquareTrace g f p := by
  let e := Module.finBasis ℝ E
  have hp := mem_chart_source E p
  let z := e.equivFunL ((chartAt E p) p)
  let G := basisCoordinateMetric g e p
  let S := basisChartTarget e p
  let F := basisCoordinateFunction e p f
  have hz : z ∈ S := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E p) p)) ∈ (chartAt E p).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E p).map_source hp
  have hopen := basisChartTarget_isOpen e p
  have hG := basisCoordinateMetric_contDiffOn g e p
  have hpos := fun q hq => basisCoordinateMetric_posDef g e p q hq
  have hF := coordinateFunction_smooth e p f
  have hLE : globalLaplacian g (gamma g f f) p =
      metricLaplacian G (CoordinateMetricBochner.metricGamma G F F) z := by
    rw [globalLaplacian_eq_basisChart g e p p hp (gamma g f f) (gamma_contMDiff g f f)]
    apply localLaplacian_congr_germ G _ _ z
    filter_upwards [hopen.mem_nhds hz] with q hq
    exact coordinateFunction_gamma g e p f f q hq
  have hLfun : basisCoordinateFunction e p (globalLaplacian g f) =ᶠ[𝓝 z]
      metricLaplacian G F := by
    filter_upwards [hopen.mem_nhds hz] with q hq
    exact coordinateFunction_laplacian g e p f q hq
  have hDL : fderiv ℝ (metricLaplacian G F) z (metricGradient G F z) =
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (globalLaplacian g f) p : E →L[ℝ] ℝ)
        (globalGradient g f p)) := by
    have h := basisCoordinateFunction_fderiv_apply e p p hp (globalLaplacian g f)
      (((globalLaplacian_contMDiff g f f.contMDiff) p).mdifferentiableAt (by simp))
      (globalGradient g f p)
    rw [hLfun.fderiv_eq, globalGradient_basisReadout g e p p hp f
      ((f.contMDiff p).mdifferentiableAt (by simp))] at h
    exact h
  have hRicci := ricci_eq_coordinateRicci g e p p hp (globalGradient g f p) (globalGradient g f p)
  simp only [globalGradient_basisReadout g e p p hp f
    ((f.contMDiff p).mdifferentiableAt (by simp))] at hRicci
  have hTrace := hessianSquareTrace_eq_coordinate g e p p hp f
  have hb := CoordinateMetricBochner.bochner_identity G S hopen hG hpos F hF z hz
  rw [← hLE, hDL, ← hRicci, ← hTrace] at hb
  exact hb

set_option backward.isDefEq.respectTransparency false in
/-- The actual original-model Gamma2 equals the actual metric Hessian
square trace plus the actual Ricci quadratic term. -/
theorem gamma2_eq_hessianSquare_add_ricci
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    gamma2 g f p = hessianSquareTrace g f p +
      ricci g p (globalGradient g f p) (globalGradient g f p) := by
  have hc : gamma g f (globalLaplacian g f) p =
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (globalLaplacian g f) p : E →L[ℝ] ℝ)
        (globalGradient g f p)) := by
    exact (g.symm p _ _).trans (globalGradient_pairing g (globalLaplacian g f) p
      (((globalLaplacian_contMDiff g f f.contMDiff) p).mdifferentiableAt (by simp))
      (globalGradient g f p))
  unfold gamma2
  rw [bochner_identity g f p, hc]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Genuine positive metric Hessian-square trace yields the actual
original-model Gamma2 bound by actual Ricci, without a curvature profile. -/
theorem gamma2_ge_ricci
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    ricci g p (globalGradient g f p) (globalGradient g f p) ≤ gamma2 g f p := by
  rw [gamma2_eq_hessianSquare_add_ricci g f p]
  exact le_add_of_nonneg_left (hessianSquareTrace_nonneg g f p)

variable [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- The proved actual completed unit-Ricci constant supplies the actual
Gamma2 lower bound in every finite dimension, including its explicit zero
completion. No lower-curvature, Gamma2 or heat profile is supplied. -/
theorem gamma2_ge_completedRicci_mul_gamma
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) (p : M) :
    completedRicciLowerConstant g * gamma g f f p ≤ gamma2 g f p :=
  (completedRicciLowerConstant_mul_inner_le g p (globalGradient g f p)).trans (gamma2_ge_ricci g f p)

end NumStability.Geometry.Manifold.FiniteModelMetricBochner
