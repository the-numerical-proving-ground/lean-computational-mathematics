import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothPositiveLogSobolev
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothContractionEnergy
import ComputationalMathematics.Geometry.Manifold.FiniteModelGradientComposition

/-!
# Actual smooth-observable exponential entropy and centered moment bounds

Genuine metric scalar-gradient calculus computes the
Fisher integrand of exp(lambda*f). Compactness supplies its actual positive
range and all exponential integrability. The proved initial smooth positive
LSI and existing actual Herbst calculus give the centered exponential bound.
No LSI, entropy or moment profile is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace NumStability.Geometry.Manifold.RiemannianSmoothExponentialEntropy

open SmoothScalarDensity RiemannianSmoothContractionEnergy RiemannianSmoothPositiveLogSobolev
open RiemannianVolumeGluing RiemannianVolumeMass FiniteModelRiemannianGradient
open FiniteModelGradientComposition FiniteModelMetricBochner FiniteModelUnitTangentCompactness
open NumStability.Probability.Herbst

private theorem exp_mul_contDiff (r : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (r*x)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private theorem deriv_exp_mul (r x : ℝ) :
    deriv (fun y : ℝ => Real.exp (r*y)) x = Real.exp (r*x)*r := by
  simpa only [mul_one] using! (((hasDerivAt_id x).const_mul r).exp).deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The genuine scalar metric-gradient chain gives the exact exponential
Fisher integrand for every real parameter, including zero. -/
theorem gamma_scaled_exp_div (f : scalarAlgebra (E := E) (M := M)) (r : ℝ) (p : M) :
    gamma g (fun q => Real.exp (r*(f : M → ℝ) q)) (fun q => Real.exp (r*(f : M → ℝ) q)) p /
      Real.exp (r*(f : M → ℝ) p) =
      r^2 * Real.exp (r*(f : M → ℝ) p) * gamma g f f p := by
  change g.inner p (globalGradient g ((fun x : ℝ => Real.exp (r*x)) ∘ (f : M → ℝ)) p)
    (globalGradient g ((fun x : ℝ => Real.exp (r*x)) ∘ (f : M → ℝ)) p) / _ = _
  rw [gradient_energy_comp g (fun x : ℝ => Real.exp (r*x)) (exp_mul_contDiff r) (f : M → ℝ) f.property p,
    deriv_exp_mul]
  change (Real.exp (r*(f : M → ℝ) p)*r)^2 * gamma g f f p / _ = _
  field_simp [(Real.exp_pos (r*(f : M → ℝ) p)).ne']

section Compact

variable [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (e : Module.Basis (Fin n) ℝ E)
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

omit [T2Space M] in
private theorem cint (F : M → ℝ) (hF : Continuous F) :
    Integrable F (normalizedChartVolume g e) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Actual positive-range bounds, the proved smooth LSI and genuine gradient
chain derive exponential entropy with the literal weighted Gamma integral. -/
theorem entropy_scaled_exp_le_weighted_gamma [PreconnectedSpace M]
    (f : scalarAlgebra (E := E) (M := M)) (r : ℝ) (hc : 0 < completedRicciLowerConstant g) :
    entropy (normalizedChartVolume g e) (fun p => Real.exp (r*(f : M → ℝ) p)) ≤
      (r^2 / (2*completedRicciLowerConstant g)) *
        (∫ p, Real.exp (r*(f : M → ℝ) p)*gamma g f f p ∂normalizedChartVolume g e) := by
  let D := |r| *‖(f : C(M,ℝ))‖
  let F := smoothComposition (fun x : ℝ => Real.exp (r*x)) (exp_mul_contDiff r) f
  have harg (p : M) : r*(f : M → ℝ) p ∈ Icc (-D) D := by
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using (f : C(M,ℝ)).norm_coe_le_norm p) (abs_nonneg r)
  have hF (p : M) : (F : M → ℝ) p ∈ Icc (Real.exp (-D)) (Real.exp D) := by
    change Real.exp (-D) ≤ Real.exp (r*(f : M → ℝ) p) ∧ Real.exp (r*(f : M → ℝ) p) ≤ Real.exp D
    exact ⟨Real.exp_le_exp.mpr (harg p).1,Real.exp_le_exp.mpr (harg p).2⟩
  have h := smooth_positive_logSobolev g e F (Real.exp (-D)) (Real.exp D) (Real.exp_pos _) hF hc
  have hval : (∫ p, gamma g F F p / (F : M → ℝ) p ∂normalizedChartVolume g e) =
      r^2 * (∫ p, Real.exp (r*(f : M → ℝ) p)*gamma g f f p ∂normalizedChartVolume g e) := by
    calc
      _ = ∫ p, r^2 * (Real.exp (r*(f : M → ℝ) p)*gamma g f f p) ∂normalizedChartVolume g e := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by
          simpa only [mul_assoc] using! gamma_scaled_exp_div g f r p
      _ = _ := integral_const_mul _ _
  rw [hval] at h
  calc
    _ ≤ (r^2 * (∫ p, Real.exp (r*(f : M → ℝ) p)*gamma g f f p ∂normalizedChartVolume g e)) /
        (2*completedRicciLowerConstant g) := h
    _ = _ := by ring

/-- A bound on the ACTUAL metric Gamma yields the precise quadratic
entropy estimate for every real exponential parameter, with no profile. -/
theorem entropy_scaled_exp_le_of_gamma_bound [PreconnectedSpace M]
    (f : scalarAlgebra (E := E) (M := M)) (K : ℝ)
    (hΓ : ∀ p, gamma g f f p ≤ K^2) (r : ℝ) (hc : 0 < completedRicciLowerConstant g) :
    entropy (normalizedChartVolume g e) (fun p => Real.exp (r*(f : M → ℝ) p)) ≤
      (K^2 / (2*completedRicciLowerConstant g))*r^2 *
        (∫ p, Real.exp (r*(f : M → ℝ) p) ∂normalizedChartVolume g e) := by
  have hExp : Continuous (fun p : M => Real.exp (r*(f : M → ℝ) p)) :=
    Real.continuous_exp.comp (continuous_const.mul (f : C(M,ℝ)).continuous)
  have hGamma : Continuous (gamma g f f) := (gamma_contMDiff g
    (⟨(f : M → ℝ),f.property⟩ : ContMDiffMap (𝓘(ℝ,E)) 𝓘(ℝ) M ℝ ∞)
    (⟨(f : M → ℝ),f.property⟩ : ContMDiffMap (𝓘(ℝ,E)) 𝓘(ℝ) M ℝ ∞)).continuous
  have hbound : (∫ p, Real.exp (r*(f : M → ℝ) p)*gamma g f f p ∂normalizedChartVolume g e) ≤
      K^2 * (∫ p, Real.exp (r*(f : M → ℝ) p) ∂normalizedChartVolume g e) := by
    rw [← integral_const_mul]
    apply integral_mono (cint g e _ (hExp.mul hGamma)) (cint g e _ (continuous_const.mul hExp))
    intro p
    exact (mul_le_mul_of_nonneg_left (hΓ p) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  calc
    _ ≤ (r^2/(2*completedRicciLowerConstant g))*
        (∫ p, Real.exp (r*(f : M → ℝ) p)*gamma g f f p ∂normalizedChartVolume g e) :=
      entropy_scaled_exp_le_weighted_gamma g e f r hc
    _ ≤ (r^2/(2*completedRicciLowerConstant g))*(K^2*
        (∫ p, Real.exp (r*(f : M → ℝ) p) ∂normalizedChartVolume g e)) :=
      mul_le_mul_of_nonneg_left hbound (div_nonneg (sq_nonneg r) (by positivity))
    _ = _ := by ring

/-- Genuine compact exponential integrability and the ACTUAL entropy bound
discharge the existing Herbst theorem for every centered positive parameter. -/
theorem integral_exp_centered_le_of_gamma_bound [PreconnectedSpace M]
    (f : scalarAlgebra (E := E) (M := M)) (K : ℝ)
    (hΓ : ∀ p, gamma g f f p ≤ K^2) (hc : 0 < completedRicciLowerConstant g)
    (r : ℝ) (hr : 0 < r) :
    (∫ p, Real.exp (r*((f : M → ℝ) p-∫ q, (f : M → ℝ) q ∂normalizedChartVolume g e))
      ∂normalizedChartVolume g e) ≤ Real.exp ((K^2/(2*completedRicciLowerConstant g))*r^2) := by
  have hExp (t : ℝ) : Integrable (fun p => Real.exp (t*(f : M → ℝ) p)) (normalizedChartVolume g e) :=
    cint g e _ (Real.continuous_exp.comp (continuous_const.mul (f : C(M,ℝ)).continuous))
  apply integral_exp_centered_le_of_entropy (normalizedChartVolume g e) (f : M → ℝ) hExp
    (K^2/(2*completedRicciLowerConstant g)) ?_ r hr
  intro t _
  exact entropy_scaled_exp_le_of_gamma_bound g e f K hΓ t hc

end Compact
end NumStability.Geometry.Manifold.RiemannianSmoothExponentialEntropy
