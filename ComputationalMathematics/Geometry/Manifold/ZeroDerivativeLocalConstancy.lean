import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Zero differential implies local constancy in ordinary manifold charts

Differentiability is an explicit premise. Ordinary chart targets are open
subsets of the real normed model space E. The manifold chain rule transports
a zero differential to a zero ordinary Fréchet derivative there; the open-set
mean-value theorem makes every preimage open. The result is local constancy,
without a connectedness premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
namespace NumStability.ManifoldZeroDerivativeLocalConstancy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) 1 M]
  {f : M → ℝ}

/-- The actual inverse-chart composition has zero ordinary Fréchet derivative on its open target. -/
theorem fderiv_chart_symm_eq_zero
    (hf : MDifferentiable (𝓘(ℝ, E)) 𝓘(ℝ) f)
    (hzero : ∀ x : M, mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f x = 0)
    (x : M) {y : E} (hy : y ∈ (chartAt E x).target) :
    fderiv ℝ (f ∘ (chartAt E x).symm) y = 0 := by
  have he : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm y :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E x) hy
  have hm : mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (f ∘ (chartAt E x).symm) y = 0 := by
    rw [mfderiv_comp y (hf ((chartAt E x).symm y)) he,
      hzero ((chartAt E x).symm y), ContinuousLinearMap.zero_comp]
  simpa only [mfderiv_eq_fderiv] using! hm

/-- A genuinely differentiable real function with zero actual manifold differential
is locally constant; the manifold need not be connected. -/
theorem isLocallyConstant_of_mfderiv_eq_zero
    (hf : MDifferentiable (𝓘(ℝ, E)) 𝓘(ℝ) f)
    (hzero : ∀ x : M, mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f x = 0) :
    IsLocallyConstant f := by
  intro t
  apply (ChartedSpace.isOpen_iff E (f ⁻¹' t)).mpr
  intro x
  have hd : DifferentiableOn ℝ (f ∘ (chartAt E x).symm) (chartAt E x).target := by
    intro y hy
    have he : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm y :=
      mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E x) hy
    exact ((hf ((chartAt E x).symm y)).comp y he).differentiableAt.differentiableWithinAt
  have hz : (chartAt E x).target.EqOn (fderiv ℝ (f ∘ (chartAt E x).symm)) 0 := by
    intro y hy
    exact fderiv_chart_symm_eq_zero hf hzero x hy
  rw [(chartAt E x).image_source_inter_eq']
  exact (chartAt E x).open_target.isOpen_inter_preimage_of_fderiv_eq_zero hd hz t

/-- Smoothness supplies the genuine differentiability premise explicitly. -/
theorem contMDiff_isLocallyConstant_of_mfderiv_eq_zero
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f)
    (hzero : ∀ x : M, mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f x = 0) :
    IsLocallyConstant f :=
  isLocallyConstant_of_mfderiv_eq_zero (hf.mdifferentiable (by simp)) hzero

end NumStability.ManifoldZeroDerivativeLocalConstancy
