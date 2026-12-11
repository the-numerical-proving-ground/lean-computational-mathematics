import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianGradient
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Actual metric gradient chain rule and smooth scalar contraction

The genuine manifold derivative chain rule and the actual
metric-dual characterization determine the gradient of a scalar composition.
The literal metric energy scales by the square of the actual scalar derivative.
An ordinary bound on that derivative gives pointwise metric-energy and metric-
length contraction. All finite original model dimensions, including zero, use
the same metric, atlas and model norm. No tangent norm instance, completed-form
normal-contraction property, pointwise Markov law or concentration profile is
introduced. An actual scalar truncation producer remains separate work.
-/

noncomputable section
set_option autoImplicit false
open Bundle
open scoped Manifold ContDiff Topology

namespace NumStability.Geometry.Manifold.FiniteModelGradientComposition

open FiniteModelRiemannianGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Only the existing actual derivative is viewed on its original E/real carriers. -/
private def scalarDifferential (f : M → ℝ) (p : M) : E →L[ℝ] ℝ :=
  mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem scalarDifferential_comp (φ : ℝ → ℝ) (f : M → ℝ) (p : M)
    (hφ : DifferentiableAt ℝ φ (f p))
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) :
    scalarDifferential (E := E) (φ ∘ f) p =
      deriv φ (f p) • scalarDifferential (E := E) f p := by
  change (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (φ ∘ f) p : E →L[ℝ] ℝ) =
    deriv φ (f p) • (mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ)
  rw [mfderiv_comp p hφ.mdifferentiableAt hf, mfderiv_eq_fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℝ φ (f p)
      (id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) u)) =
    deriv φ (f p) *
      id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) u)
  exact fderiv_eq_deriv_mul

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
private theorem eq_of_metric_pairing (p : M) (v w : E)
    (h : ∀ u : E, g.inner p v u = g.inner p w u) : v = w := by
  let z : E := v - w
  have hz : g.inner p z z = 0 := by
    have hfirst := congrArg (fun L : E →L[ℝ] ℝ => L z) (map_sub (g.inner p) v w)
    calc
      g.inner p z z = g.inner p v z - g.inner p w z := hfirst
      _ = 0 := sub_eq_zero.mpr (h z)
  have hzero : z = 0 := by
    by_contra hne
    exact (ne_of_gt (g.pos p z hne)) hz
  exact sub_eq_zero.mp hzero

variable [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
private theorem gradient_pairing (f : M → ℝ) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p) (u : E) :
    g.inner p (globalGradient g f p) u = scalarDifferential (E := E) f p u :=
  globalGradient_pairing g f p hf u

set_option backward.isDefEq.respectTransparency false in
/-- Actual derivative composition and actual positive-metric duality prove the gradient chain rule. -/
theorem globalGradient_comp (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    globalGradient g (φ ∘ f) p = deriv φ (f p) • globalGradient g f p := by
  have hfp := (hf p).mdifferentiableAt (by simp)
  have hφp : DifferentiableAt ℝ φ (f p) :=
    hφ.differentiable (by simp) (f p)
  have hcp : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) (φ ∘ f) p :=
    hφp.comp_mdifferentiableAt hfp
  apply eq_of_metric_pairing g p
  intro u
  rw [gradient_pairing g (φ ∘ f) p hcp u,
    scalarDifferential_comp φ f p hφp hfp]
  simp only [smul_apply, smul_eq_mul]
  rw [← gradient_pairing g f p hfp u]
  simp only [map_smul, smul_apply, smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric gradient energy scales by the square of the actual scalar derivative. -/
theorem gradient_energy_comp (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    g.inner p (globalGradient g (φ ∘ f) p) (globalGradient g (φ ∘ f) p) =
      (deriv φ (f p)) ^ 2 * g.inner p (globalGradient g f p) (globalGradient g f p) := by
  rw [globalGradient_comp g φ hφ f hf p]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A genuine scalar derivative bound yields pointwise contraction of actual metric energy. -/
theorem gradient_energy_comp_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hbound : ∀ r : ℝ, |deriv φ r| ≤ 1) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    g.inner p (globalGradient g (φ ∘ f) p) (globalGradient g (φ ∘ f) p) ≤
      g.inner p (globalGradient g f p) (globalGradient g f p) := by
  rw [gradient_energy_comp g φ hφ f hf p]
  have hs : (deriv φ (f p)) ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ (abs_nonneg (deriv φ (f p))) zero_le_one).mpr (hbound (f p))
    simpa only [sq_abs, one_pow] using h
  have hfp := (hf p).mdifferentiableAt (by simp)
  have hn := globalGradient_energy_nonneg g f p hfp
  rw [← globalGradient_pairing g f p hfp (globalGradient g f p)] at hn
  exact (mul_le_mul_of_nonneg_right hs hn).trans_eq (one_mul _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric length, expressed by its literal pairing, also contracts without a new tangent norm. -/
theorem gradient_metricLength_comp_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hbound : ∀ r : ℝ, |deriv φ r| ≤ 1) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    Real.sqrt (g.inner p (globalGradient g (φ ∘ f) p) (globalGradient g (φ ∘ f) p)) ≤
      Real.sqrt (g.inner p (globalGradient g f p) (globalGradient g f p)) :=
  Real.sqrt_le_sqrt (gradient_energy_comp_le g φ hφ hbound f hf p)


end NumStability.Geometry.Manifold.FiniteModelGradientComposition
