import ComputationalMathematics.Geometry.Manifold.RiemannianIntegratedBochner
import ComputationalMathematics.Geometry.Manifold.FiniteModelLaplacianComposition
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-!
# Exponentially weighted Bochner identities for actual normalized metric volume

All operators, gradient pairings,
completed unit-Ricci constants and normalized measures are the existing actual
objects of the given smooth metric. Compactness gives integrability of the
literal smooth weighted functions. Genuine metric Green and the actual
exponential gradient chain rule give the weighted Gamma2 identity; positivity
of the exponential transfers the actual pointwise Ricci bound to its integral.

The original finite-dimensional model, atlas, tangent and L2 norms are retained.
Empty coordinate index types and intrinsic dimension zero are included, with
no orientability or positive-curvature assumption. These are smooth-function
lemmas: no spatial regularity of a heat orbit, time differentiation, Fisher
identity, entropy dissipation or log-Sobolev inequality is asserted.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology Manifold ContDiff

namespace NumStability.Geometry.Manifold.RiemannianWeightedBochner

open FiniteModelMetricBochner FiniteModelNormalizedLaplacian
open FiniteModelGradientComposition FiniteModelRiemannianGradient
open FiniteModelRiemannianLaplacian RiemannianVolumeMass RiemannianVolumeGluing
open FiniteModelUnitTangentCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
private theorem gamma_exp_left (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (h : M → ℝ) (p : M) :
    gamma g (Real.exp ∘ f) h p = Real.exp (f p) * gamma g f h p := by
  unfold gamma
  rw [globalGradient_comp g Real.exp Real.contDiff_exp f hf p]
  simp only [Real.deriv_exp, map_smul, smul_apply, smul_eq_mul]

section Compact

variable [CompactSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [T2Space M] in
private theorem continuous_integrable (e : Module.Basis ι ℝ E)
    (F : M → ℝ) (hF : Continuous F) : Integrable F (normalizedChartVolume g e) := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

omit [T2Space M] in
/-- The literal exponentially weighted actual Gamma2 is integrable, with
no boundedness or integrability profile supplied by the caller. -/
theorem exp_mul_gamma2_integrable (e : Module.Basis ι ℝ E)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    Integrable (fun p => Real.exp (f p) * gamma2 g f p) (normalizedChartVolume g e) := by
  have hL := globalLaplacian_contMDiff g f f.contMDiff
  let Lf : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞ := ⟨globalLaplacian g f, hL⟩
  have hq := gamma_contMDiff g f f
  have hLq := globalLaplacian_contMDiff g (gamma g f f) hq
  have hcross := gamma_contMDiff g f Lf
  have hΓ₂ : Continuous (gamma2 g f) :=
    (continuous_const.mul hLq.continuous).sub hcross.continuous
  exact continuous_integrable g e _ ((Real.continuous_exp.comp f.contMDiff.continuous).mul hΓ₂)

/-- Actual metric Green and the actual exponential gradient chain rule give
both negative terms of the weighted Gamma2 identity. -/
theorem integral_exp_mul_gamma2_eq (e : Module.Basis ι ℝ E)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    (∫ p, Real.exp (f p) * gamma2 g f p ∂normalizedChartVolume g e) =
      -(∫ p, Real.exp (f p) * gamma g f (globalLaplacian g f) p
        ∂normalizedChartVolume g e) -
      (1 / 2 : ℝ) * (∫ p, Real.exp (f p) * gamma g f (gamma g f f) p
        ∂normalizedChartVolume g e) := by
  have hL := globalLaplacian_contMDiff g f f.contMDiff
  let Lf : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞ := ⟨globalLaplacian g f, hL⟩
  have hq := gamma_contMDiff g f f
  have hexp : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Real.exp ∘ f) :=
    Real.contDiff_exp.contMDiff.comp f.contMDiff
  have hGreen := normalizedLaplacian_green_identity g e (Real.exp ∘ f)
    (gamma g f f) hexp hq
  have hLap : Integrable (fun p => Real.exp (f p) * globalLaplacian g (gamma g f f) p)
      (normalizedChartVolume g e) := hGreen.1
  have hcross : Integrable (fun p => Real.exp (f p) * gamma g f (globalLaplacian g f) p)
      (normalizedChartVolume g e) :=
    continuous_integrable g e _
      ((Real.continuous_exp.comp f.contMDiff.continuous).mul (gamma_contMDiff g f Lf).continuous)
  have hpair : (∫ p, g.inner p (globalGradient g (Real.exp ∘ f) p)
      (globalGradient g (gamma g f f) p) ∂normalizedChartVolume g e) =
      ∫ p, Real.exp (f p) * gamma g f (gamma g f f) p ∂normalizedChartVolume g e := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p =>
      gamma_exp_left g f f.contMDiff (gamma g f f) p
  have hweightedGreen :
      (∫ p, Real.exp (f p) * globalLaplacian g (gamma g f f) p
        ∂normalizedChartVolume g e) =
      -(∫ p, Real.exp (f p) * gamma g f (gamma g f f) p
        ∂normalizedChartVolume g e) := by
    simpa only [Function.comp_apply, hpair] using hGreen.2.2
  calc
    _ = ∫ p, (1 / 2 : ℝ) *
        (Real.exp (f p) * globalLaplacian g (gamma g f f) p) -
        Real.exp (f p) * gamma g f (globalLaplacian g f) p
        ∂normalizedChartVolume g e := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by unfold gamma2; ring
    _ = (1 / 2 : ℝ) *
        (∫ p, Real.exp (f p) * globalLaplacian g (gamma g f f) p
          ∂normalizedChartVolume g e) -
        ∫ p, Real.exp (f p) * gamma g f (globalLaplacian g f) p
          ∂normalizedChartVolume g e := by
      rw [integral_sub (hLap.const_mul (1 / 2 : ℝ)) hcross, integral_const_mul]
    _ = _ := by rw [hweightedGreen]; ring

/-- The proved completed unit-Ricci constant bounds the literal weighted
smooth gradient energy in every finite dimension, with no sign assumption. -/
theorem completedRicci_mul_integral_exp_gamma_le (e : Module.Basis ι ℝ E)
    (f : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) :
    completedRicciLowerConstant g *
        (∫ p, Real.exp (f p) * gamma g f f p ∂normalizedChartVolume g e) ≤
      ∫ p, Real.exp (f p) * gamma2 g f p ∂normalizedChartVolume g e := by
  have hI : Integrable (fun p => Real.exp (f p) * gamma g f f p)
      (normalizedChartVolume g e) :=
    continuous_integrable g e _
      ((Real.continuous_exp.comp f.contMDiff.continuous).mul (gamma_contMDiff g f f).continuous)
  rw [← integral_const_mul]
  apply integral_mono (hI.const_mul (completedRicciLowerConstant g))
    (exp_mul_gamma2_integrable g e f)
  intro p
  calc
    completedRicciLowerConstant g * (Real.exp (f p) * gamma g f f p) =
        Real.exp (f p) * (completedRicciLowerConstant g * gamma g f f p) := by ring
    _ ≤ Real.exp (f p) * gamma2 g f p :=
      mul_le_mul_of_nonneg_left (gamma2_ge_completedRicci_mul_gamma g f p)
        (Real.exp_pos _).le

end Compact
end NumStability.Geometry.Manifold.RiemannianWeightedBochner
