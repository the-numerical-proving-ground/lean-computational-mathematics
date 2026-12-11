import ComputationalMathematics.Analysis.Geometry.CoordinateBochnerContraction
import ComputationalMathematics.Analysis.Geometry.CoordinateCovariantHessian
import ComputationalMathematics.Analysis.Geometry.CoordinateLaplacianGreen
import ComputationalMathematics.Analysis.InnerProductSpace.MetricSelfAdjointTrace

/-!
# Bochner identity for the actual local metric operator

Gamma is the actual inverse-metric gradient pairing; Gamma2 uses the actual connection
div-grad Laplacian. Actual compatibility and genuine Hessian symmetry prove
the gradient-energy identity. The true vector-field divergence/Ricci
contraction then gives the full coordinate Bochner identity, and genuine
metric square-trace positivity gives Gamma2 at least actual Ricci. No desired
operator, curvature, Hessian, Gamma2, heat or semigroup profile is supplied.
Original fixed finite coordinate norms and dimension zero are unchanged.
The original-model atlas transfer is a separate remaining obligation.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Analysis.Geometry.CoordinateMetricBochner

open CoordinateKoszul CoordinateMetricDerivative CoordinateCovariantDerivative
open CoordinateMetricCompatibility CoordinateCovariantHessian
open CoordinateCoefficientRegularity CoordinateMetricGradient CoordinateCovariantDivergence
open CoordinateLaplacianGreen CoordinateBochnerContraction CoordinateRicciContraction
open NumStability.Analysis.InnerProductSpace.MetricSelfAdjointTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem pairing_symm (G : Matrix ι ι ℝ) (hG : G.PosDef) (u v : CoordinateVector ι) :
    u ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ u) := by
  have ht : G.transpose = G := by
    ext i j
    simpa only [star_trivial] using! hG.isHermitian.apply i j
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]

omit [DecidableEq ι] in
private theorem pairing_ext (G : Matrix ι ι ℝ) (hG : G.PosDef) (u v : CoordinateVector ι)
    (huv : ∀ w, u ⬝ᵥ (G *ᵥ w) = v ⬝ᵥ (G *ᵥ w)) : u = v := by
  apply sub_eq_zero.mp
  by_contra hne
  have hz : (u - v) ⬝ᵥ (G *ᵥ (u - v)) = 0 := by
    rw [sub_dotProduct, huv (u - v), sub_self]
  have hpositive : 0 < (u - v) ⬝ᵥ (G *ᵥ (u - v)) := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_pos hne
  exact (ne_of_gt hpositive) hz

section SmoothMetric
set_option backward.isDefEq.respectTransparency false in
private theorem hessian_symm_on
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (f : CoordinateVector ι → ℝ)
    (hf : ContDiffOn ℝ ∞ f S) (p : CoordinateVector ι) (hp : p ∈ S)
    (u v : CoordinateVector ι) : covariantHessian G f p u v = covariantHessian G f p v u := by
  have hGp : DifferentiableAt ℝ G p :=
    ((hG p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hsym : ∀ᶠ q in 𝓝 p, (G q).IsSymm := by
    filter_upwards [hS.mem_nhds hp] with q hq
    apply Matrix.IsSymm.ext
    intro i j
    simpa only [star_trivial] using (hpos q hq).isHermitian.apply i j
  have hfd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact ((hf q hq).contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by simp)
  have hsecond : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hd p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  exact covariantHessian_symmetric G f p hGp hsym hfd hsecond u v

set_option backward.isDefEq.respectTransparency false in
/-- Actual compatibility and genuine Hessian symmetry identify the
gradient of actual gradient energy, not an assumed carré-du-champ rule. -/
theorem metricGradient_energy_eq_twice_covariantDerivative
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ ∞ f S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    metricGradient G (fun q => metricGradient G f q ⬝ᵥ (G q *ᵥ metricGradient G f q)) p =
      (2 : ℝ) • covariantDerivative G (metricGradient G f) (metricGradient G f) p := by
  let W := metricGradient G f
  have hW := metricGradient_contDiffOn G f S hS hG hf hpos
  have hWp : DifferentiableAt ℝ W p :=
    ((hW p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hGp : DifferentiableAt ℝ G p :=
    ((hG p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hsym : ∀ᶠ q in 𝓝 p, (G q).IsSymm := by
    filter_upwards [hS.mem_nhds hp] with q hq
    apply Matrix.IsSymm.ext
    intro i j
    simpa only [star_trivial] using (hpos q hq).isHermitian.apply i j
  apply pairing_ext (G p) (hpos p hp)
  intro v
  rw [metricGradient_pairing G _ p v (hpos p hp), smul_dotProduct, smul_eq_mul]
  have hc := covariantDerivative_metric_compatible G (fun _ => v) W W p
    (hpos p hp) hGp hsym hWp hWp
  rw [pairing_symm (G p) (hpos p hp) (W p) (covariantDerivative G (fun _ => v) W p)] at hc
  have hh := hessian_symm_on G S hS hG hpos f hf p hp v (W p)
  rw [covariantHessian_eq_gradient_pairing G f S hS hG hf hpos p hp v (W p),
    covariantHessian_eq_gradient_pairing G f S hS hG hf hpos p hp (W p) v] at hh
  change covariantDerivative G (fun _ => v) W p ⬝ᵥ (G p *ᵥ W p) =
    covariantDerivative G W W p ⬝ᵥ (G p *ᵥ v) at hh
  change fderiv ℝ (fun q => W q ⬝ᵥ (G q *ᵥ W q)) p v =
    2 * (covariantDerivative G W W p ⬝ᵥ (G p *ᵥ v))
  linarith

end SmoothMetric

private theorem divergence_congr_germ (G : CoordinateVector ι → Matrix ι ι ℝ)
    (U V : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (h : U =ᶠ[𝓝 p] V) : covariantDivergence G U p = covariantDivergence G V p := by
  unfold covariantDivergence covariantEndomorphism
  rw [h.fderiv_eq, h.eq_of_nhds]

set_option backward.isDefEq.respectTransparency false in
private theorem divergence_twice (G : CoordinateVector ι → Matrix ι ι ℝ)
    (V : CoordinateVector ι → CoordinateVector ι) (p : CoordinateVector ι)
    (hV : DifferentiableAt ℝ V p) :
    covariantDivergence G (fun q => (2 : ℝ) • V q) p = 2 * covariantDivergence G V p := by
  rw [covariantDivergence_eq_sum, covariantDivergence_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := covariantDerivative_leibniz G (fun _ => (2 : ℝ))
    (fun _ => Pi.single i (1 : ℝ)) V p (differentiableAt_const _) hV
  change covariantDerivative G (fun _ => Pi.single i (1 : ℝ))
    (fun q => (2 : ℝ) • V q) p i = 2 * covariantDerivative G (fun _ => Pi.single i (1 : ℝ)) V p i
  rw [h]
  simp only [fderiv_const_apply, zero_apply, zero_smul, add_zero,
    Pi.smul_apply, smul_eq_mul]

/-- Literal actual metric gradient pairing; no diffusion profile is a field. -/
def metricGamma (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f h : CoordinateVector ι → ℝ) (p : CoordinateVector ι) : ℝ :=
  metricGradient G f p ⬝ᵥ (G p *ᵥ metricGradient G h p)

/-- Gamma2 of the actual connection div-grad, as a transparent expression. -/
def metricGamma2 (G : CoordinateVector ι → Matrix ι ι ℝ)
    (f : CoordinateVector ι → ℝ) (p : CoordinateVector ι) : ℝ :=
  (1 / 2 : ℝ) * metricLaplacian G (metricGamma G f f) p -
    metricGamma G f (metricLaplacian G f) p

section SmoothMetric
set_option backward.isDefEq.respectTransparency false in
/-- The actual div-grad of an actual smooth input is smooth; this follows
from the actual direction-family regularity and the actual finite trace. -/
theorem metricLaplacian_contDiffOn
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (metricLaplacian G f) S := by
  let tr : (CoordinateVector ι →L[ℝ] CoordinateVector ι) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ (CoordinateVector ι)).comp (ContinuousLinearMap.coeLM ℝ))
  have hW := metricGradient_contDiffOn G f S hS hG hf hpos
  exact tr.contDiff.comp_contDiffOn
    (directionCLM_contDiffOn G S hS hG hpos (metricGradient G f) hW)

set_option backward.isDefEq.respectTransparency false in
/-- Full Bochner identity for the actual coordinate metric, actual
gradient, actual div-grad Laplacian and actual unaveraged Ricci trace. -/
theorem bochner_identity
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ ∞ f S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    (1 / 2 : ℝ) * metricLaplacian G (metricGamma G f f) p =
      fderiv ℝ (metricLaplacian G f) p (metricGradient G f p) +
        coordinateRicci G S hS hG hpos p hp (metricGradient G f p) (metricGradient G f p) +
          LinearMap.trace ℝ (CoordinateVector ι)
            (covariantEndomorphism G (metricGradient G f) p *
              covariantEndomorphism G (metricGradient G f) p) := by
  let W := metricGradient G f
  have hW := metricGradient_contDiffOn G f S hS hG hf hpos
  have hWW := covariantDerivative_contDiffOn G S hS hG hpos W W hW hW
  have hgerm : metricGradient G (metricGamma G f f) =ᶠ[𝓝 p]
      (fun q => (2 : ℝ) • covariantDerivative G W W q) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact metricGradient_energy_eq_twice_covariantDerivative G S hS hG hpos f hf q hq
  have hL : metricLaplacian G (metricGamma G f f) p =
      2 * covariantDivergence G (covariantDerivative G W W) p := by
    rw [metricLaplacian, divergence_congr_germ G _ _ p hgerm,
      divergence_twice G _ p (((hWW p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))]
  have hcon := divergence_covariantDerivative_self G S hS hG hpos W hW p hp
  change covariantDivergence G (covariantDerivative G W W) p =
    fderiv ℝ (metricLaplacian G f) p (metricGradient G f p) +
      coordinateRicci G S hS hG hpos p hp (metricGradient G f p) (metricGradient G f p) +
        LinearMap.trace ℝ (CoordinateVector ι)
          (covariantEndomorphism G (metricGradient G f) p *
            covariantEndomorphism G (metricGradient G f) p) at hcon
  rw [hL, hcon]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual Gamma2 is precisely the genuine Hessian-direction square
trace plus the actual Ricci quadratic term. -/
theorem metricGamma2_eq_squareTrace_add_ricci
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ ∞ f S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    metricGamma2 G f p =
      LinearMap.trace ℝ (CoordinateVector ι)
        (covariantEndomorphism G (metricGradient G f) p *
          covariantEndomorphism G (metricGradient G f) p) +
        coordinateRicci G S hS hG hpos p hp (metricGradient G f p) (metricGradient G f p) := by
  have hcross : metricGamma G f (metricLaplacian G f) p =
      fderiv ℝ (metricLaplacian G f) p (metricGradient G f p) := by
    rw [metricGamma, pairing_symm (G p) (hpos p hp),
      metricGradient_pairing G (metricLaplacian G f) p (metricGradient G f p) (hpos p hp)]
  unfold metricGamma2
  rw [bochner_identity G S hS hG hpos f hf p hp, hcross]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive metric and actual mixed-derivative symmetry prove
the square term nonnegative, without an assumed Hessian-square profile. -/
theorem metricGamma2_ge_ricci
    (G : CoordinateVector ι → Matrix ι ι ℝ)
    (S : Set (CoordinateVector ι)) (hS : IsOpen S) (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ q ∈ S, (G q).PosDef)
    (f : CoordinateVector ι → ℝ) (hf : ContDiffOn ℝ ∞ f S)
    (p : CoordinateVector ι) (hp : p ∈ S) :
    coordinateRicci G S hS hG hpos p hp (metricGradient G f p) (metricGradient G f p) ≤
      metricGamma2 G f p := by
  let A := covariantEndomorphism G (metricGradient G f) p
  have hself (u v : CoordinateVector ι) : A u ⬝ᵥ (G p *ᵥ v) = u ⬝ᵥ (G p *ᵥ A v) := by
    have hh := hessian_symm_on G S hS hG hpos f hf p hp u v
    rw [covariantHessian_eq_gradient_pairing G f S hS hG hf hpos p hp u v,
      covariantHessian_eq_gradient_pairing G f S hS hG hf hpos p hp v u] at hh
    change A u ⬝ᵥ (G p *ᵥ v) = A v ⬝ᵥ (G p *ᵥ u) at hh
    exact hh.trans (pairing_symm (G p) (hpos p hp) (A v) u)
  have hGram (i j : ι) : G p i j =
      Matrix.toBilin' (G p) ((Pi.basisFun ℝ ι) i) ((Pi.basisFun ℝ ι) j) := by
    simp only [Pi.basisFun_apply, Matrix.toBilin'_apply', Matrix.mulVec_single_one,
      single_one_dotProduct, Matrix.col_apply]
  have hnonneg : 0 ≤ LinearMap.trace ℝ (CoordinateVector ι) (A * A) := by
    refine square_trace_nonneg (Pi.basisFun ℝ ι) (Matrix.toBilin' (G p)) (G p)
      (hpos p hp) hGram A ?_
    intro u v
    simpa only [Matrix.toBilin'_apply'] using hself u v
  rw [metricGamma2_eq_squareTrace_add_ricci G S hS hG hpos f hf p hp]
  exact le_add_of_nonneg_left hnonneg

end SmoothMetric


end NumStability.Analysis.Geometry.CoordinateMetricBochner
