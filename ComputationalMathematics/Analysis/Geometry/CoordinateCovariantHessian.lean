import ComputationalMathematics.Analysis.Geometry.CoordinateMetricGradient
import ComputationalMathematics.Analysis.Geometry.CoordinateMetricCompatibility
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-!
# Actual covariant Hessian and gradient pairing

The Hessian uses the actual second Frechet derivative and actual metric-derived
connection coefficient. Symmetry follows from actual second-derivative symmetry
and the derived torsion identity. Differentiating genuine metric-gradient duality
and using proved compatibility identifies it with the actual covariant derivative
of the gradient. No Hessian, gradient derivative or pairing profile is assumed.
Every finite model, including empty, keeps its existing norm.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators Matrix ContDiff Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateCovariantHessian
open CoordinateKoszul CoordinateMetricDerivative CoordinateCovariantDerivative
open CoordinateMetricCompatibility CoordinateMetricGradient CoordinateCoefficientRegularity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual covariant Hessian of a scalar function. -/
def covariantHessian (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p u v : CoordinateVector ι) : ℝ :=
  fderiv ℝ (fderiv ℝ f) p u v - fderiv ℝ f p (coordinateCoefficient G p u v)

/-- Genuine local twice differentiability, without continuous second derivatives,
is enough for symmetry of the actual covariant Hessian. -/
theorem covariantHessian_symmetric (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p : CoordinateVector ι)
    (hG : DifferentiableAt ℝ G p) (hS : ∀ᶠ q in 𝓝 p, (G q).IsSymm)
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ f) p) (u v : CoordinateVector ι) :
    covariantHessian G f p u v = covariantHessian G f p v u := by
  have hnear := hf.mono (fun _ h => h.hasFDerivAt)
  have hsym := second_derivative_symmetric_of_eventually_of_real hnear h₂.hasFDerivAt u v
  rw [covariantHessian, covariantHessian, hsym,
    coordinateCoefficient_symmetric G p hG hS u v]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the actual metric-gradient pairing gives the actual
second differential, with no assumed derivative identity. -/
theorem metricGradient_pairing_derivative
    (G : CoordinateVector ι → Matrix ι ι ℝ) (f : CoordinateVector ι → ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hpos : ∀ q ∈ S, (G q).PosDef) (p : CoordinateVector ι) (hp : p ∈ S)
    (u v : CoordinateVector ι) :
    fderiv ℝ (fun q => metricGradient G f q ⬝ᵥ (G q *ᵥ v)) p u =
      fderiv ℝ (fderiv ℝ f) p u v := by
  have heq : (fun q => metricGradient G f q ⬝ᵥ (G q *ᵥ v)) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ f q v) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact metricGradient_pairing G f q v (hpos q hq)
  rw [heq.fderiv_eq]
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hd p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Hessian is the metric pairing with the constructed actual
covariant derivative of the actual metric gradient. -/
theorem covariantHessian_eq_gradient_pairing
    (G : CoordinateVector ι → Matrix ι ι ℝ) (f : CoordinateVector ι → ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S)
    (hG : ContDiffOn ℝ ∞ G S) (hf : ContDiffOn ℝ ∞ f S)
    (hpos : ∀ q ∈ S, (G q).PosDef) (p : CoordinateVector ι) (hp : p ∈ S)
    (u v : CoordinateVector ι) :
    covariantHessian G f p u v =
      covariantDerivative G (fun _ => u) (metricGradient G f) p ⬝ᵥ (G p *ᵥ v) := by
  have hGdiff : DifferentiableAt ℝ G p :=
    ((hG p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hgradDiff : DifferentiableAt ℝ (metricGradient G f) p :=
    (((metricGradient_contDiffOn G f S hS hG hf hpos) p hp).contDiffAt
      (hS.mem_nhds hp)).differentiableAt (by simp)
  have hsym : ∀ᶠ q in 𝓝 p, (G q).IsSymm := by
    filter_upwards [hS.mem_nhds hp] with q hq
    apply Matrix.IsSymm.ext
    intro i j
    simpa only [star_trivial] using (hpos q hq).isHermitian.apply i j
  have hc := covariantDerivative_metric_compatible G (fun _ => u) (metricGradient G f)
    (fun _ => v) p (hpos p hp) hGdiff hsym hgradDiff (differentiableAt_const v)
  rw [metricGradient_pairing_derivative G f S hS hf hpos p hp u v] at hc
  have hconst : covariantDerivative G (fun _ => u) (fun _ => v) p =
      coordinateCoefficient G p u v := by
    simp only [covariantDerivative, fderiv_const_apply, zero_apply, zero_add]
  rw [hconst, metricGradient_pairing G f p (coordinateCoefficient G p u v) (hpos p hp)] at hc
  unfold covariantHessian
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- The actual Hessian evaluated on actual smooth fields is smooth. -/
theorem covariantHessian_contDiffOn
    (G : CoordinateVector ι → Matrix ι ι ℝ) (f : CoordinateVector ι → ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S)
    (hG : ContDiffOn ℝ ∞ G S) (hf : ContDiffOn ℝ ∞ f S)
    (hpos : ∀ p ∈ S, (G p).PosDef)
    (U V : CoordinateVector ι → CoordinateVector ι)
    (hU : ContDiffOn ℝ ∞ U S) (hV : ContDiffOn ℝ ∞ V S) :
    ContDiffOn ℝ ∞ (fun p => covariantHessian G f p (U p) (V p)) S := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by simp)
  have hd₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) S := hd.fderiv_of_isOpen hS (by simp)
  exact ((hd₂.clm_apply hU).clm_apply hV).sub
    (hd.clm_apply (coordinateCoefficient_eval_contDiffOn G S hS hG hpos U V hU hV))

end NumStability.Analysis.Geometry.CoordinateCovariantHessian
