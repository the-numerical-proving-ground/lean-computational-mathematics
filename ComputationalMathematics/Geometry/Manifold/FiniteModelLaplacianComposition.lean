import ComputationalMathematics.Geometry.Manifold.FiniteModelLaplacianCalculus
import ComputationalMathematics.Geometry.Manifold.FiniteModelGradientComposition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth scalar chain rule for the actual metric Laplacian

The existing metric gradient chain rule and genuine covariant divergence
Leibniz law give the second-order scalar chain rule for the actual div-grad
operator. The exponential formula uses its actual first and second derivatives.
All finite original model dimensions, including zero, retain the same metric,
atlas, model norm and tangent structures. The results require smooth inputs;
no compactness, volume normalization or heat regularity is assumed.
-/

noncomputable section
set_option autoImplicit false
open Bundle
open scoped Manifold ContDiff Topology

namespace NumStability.Geometry.Manifold.FiniteModelLaplacianComposition

open FiniteModelRiemannianGradient FiniteModelRiemannianDivergence
open FiniteModelRiemannianLaplacian FiniteModelGradientComposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The true gradient chain rule and true connection-trace Leibniz law
give the chain rule for the existing metric Laplacian. -/
theorem globalLaplacian_comp (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    globalLaplacian g (φ ∘ f) p =
      deriv φ (f p) * globalLaplacian g f p +
        deriv (deriv φ) (f p) * g.inner p (globalGradient g f p) (globalGradient g f p) := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hc : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun q => deriv φ (f q)) :=
    hφ'.contMDiff.comp hf
  have hgrad : globalGradient g (φ ∘ f) =
      (fun q => deriv φ (f q) • globalGradient g f q) :=
    funext (globalGradient_comp g φ hφ f hf)
  unfold globalLaplacian
  rw [hgrad, globalDivergence_smul g (fun q => deriv φ (f q)) (globalGradient g f) p
    ((hc p).mdifferentiableAt (by simp))
    (((globalGradient_contMDiff g f hf) p).mdifferentiableAt (by simp))]
  rw [← globalGradient_pairing g (fun q => deriv φ (f q)) p
    ((hc p).mdifferentiableAt (by simp)) (globalGradient g f p),
    show globalGradient g (fun q => deriv φ (f q)) p =
      deriv (deriv φ) (f p) • globalGradient g f p from
      globalGradient_comp g (deriv φ) hφ' f hf p]
  simp only [map_smul, smul_apply, smul_eq_mul]

/-- The actual exponential has the corresponding exact metric Laplacian. -/
theorem globalLaplacian_exp (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    globalLaplacian g (Real.exp ∘ f) p =
      Real.exp (f p) * (globalLaplacian g f p +
        g.inner p (globalGradient g f p) (globalGradient g f p)) := by
  rw [globalLaplacian_comp g Real.exp Real.contDiff_exp f hf p]
  simp only [Real.deriv_exp]
  ring

end NumStability.Geometry.Manifold.FiniteModelLaplacianComposition
