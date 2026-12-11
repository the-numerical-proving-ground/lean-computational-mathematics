import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianLaplacian
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Ring

/-!
# Actual original-model gradient and Laplacian differential calculus

Genuine metric duality and actual
manifold derivative rules prove gradient constants, additivity and real-scalar
and product laws. Actual canonical connection additivity/Leibniz and literal
trace prove divergence linearity. The actual constructed L = div grad then
annihilates constants, is real linear and satisfies its genuine scalar product
rule with twice the actual gradient pairing. No diffusion, linear-operator,
gradient, Green, density, heat or concentration profile is assumed. Original E
norms and ChartedSpace E M are retained, including every finite zero endpoint.
The actual operators and scalar derivatives are unchanged; private differential
notation only exposes their original underlying E/real carriers. No compactness,
volume normalization, tangent norm or global instance is introduced. Density
and closed operator realizations are separate results.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelLaplacianCalculus

open FiniteModelRiemannianGradient FiniteModelRiemannianDivergence FiniteModelRiemannianLaplacian
open FiniteModelRiemannianConnection BasisConnectionGluing
open NumStability.Analysis.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The actual manifold derivative, viewed on the SAME original E/real
carriers; this is not a supplied or replacement differential. -/
private def scalarDifferential (f : M → ℝ) (p : M) : E →L[ℝ] ℝ :=
  mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem scalarDifferential_const (c : ℝ) (p : M) :
    scalarDifferential (E := E) (fun _ : M => c) p = 0 := mfderiv_const

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem scalarDifferential_add (f h : M → ℝ) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p)
    (hh : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) h p) :
    scalarDifferential (E := E) (f + h) p = scalarDifferential (E := E) f p + scalarDifferential (E := E) h p :=
  mfderiv_add hf hh

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem scalarDifferential_mul (f h : M → ℝ) (p : M)
    (hf : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) f p)
    (hh : MDifferentiableAt (𝓘(ℝ, E)) 𝓘(ℝ) h p) :
    scalarDifferential (E := E) (f * h) p = f p • scalarDifferential (E := E) h p + h p • scalarDifferential (E := E) f p := by
  have hdf : HasMFDerivAt (𝓘(ℝ, E)) 𝓘(ℝ) f p (scalarDifferential (E := E) f p) := hf.hasMFDerivAt
  have hdh : HasMFDerivAt (𝓘(ℝ, E)) 𝓘(ℝ) h p (scalarDifferential (E := E) h p) := hh.hasMFDerivAt
  exact (hdf.mul hdh).mfderiv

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
/-- The true gradient of a constant is zero, by actual scalar derivative
and actual positive-metric duality. -/
theorem globalGradient_const (c : ℝ) (p : M) :
    globalGradient g (fun _ : M => c) p = 0 := by
  apply eq_of_metric_pairing g p
  intro u
  rw [gradient_pairing g _ p mdifferentiableAt_const u, scalarDifferential_const (E := E)]
  simp only [zero_apply, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Actual derivative additivity and genuine metric duality imply the
gradient additivity law for actual smooth scalar inputs. -/
theorem globalGradient_add (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) (p : M) :
    globalGradient g (f + h) p = globalGradient g f p + globalGradient g h p := by
  have hfp := (hf p).mdifferentiableAt (by simp)
  have hhp := (hh p).mdifferentiableAt (by simp)
  apply eq_of_metric_pairing g p
  intro u
  rw [gradient_pairing g (f + h) p (hfp.add hhp) u, scalarDifferential_add (E := E) f h p hfp hhp]
  simp only [add_apply]
  rw [← gradient_pairing g f p hfp u, ← gradient_pairing g h p hhp u]
  simp only [map_add, add_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The actual scalar product derivative and genuine duality give the
metric gradient product law, not a supplied first-order operator profile. -/
theorem globalGradient_mul (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) (p : M) :
    globalGradient g (f * h) p = f p • globalGradient g h p + h p • globalGradient g f p := by
  have hfp := (hf p).mdifferentiableAt (by simp)
  have hhp := (hh p).mdifferentiableAt (by simp)
  apply eq_of_metric_pairing g p
  intro u
  rw [gradient_pairing g (f * h) p (hfp.mul hhp) u, scalarDifferential_mul (E := E) f h p hfp hhp]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← gradient_pairing g h p hhp u, ← gradient_pairing g f p hfp u]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine gradient homogeneity under every actual real constant. -/
theorem globalGradient_const_mul (c : ℝ) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    globalGradient g (fun q => c * f q) p = c • globalGradient g f p := by
  have h := globalGradient_mul g (fun _ : M => c) f contMDiff_const hf p
  rw [globalGradient_const g c p] at h
  simpa only [smul_zero, add_zero] using! h

set_option backward.isDefEq.respectTransparency false in
/-- Actual canonical second-slot connection additivity induces additivity
of its genuine direction map and literal original-model trace. -/
theorem globalDivergence_add
    (V W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun p => TotalSpace.mk' E p (V p)))
    (hW : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun p => TotalSpace.mk' E p (W p))) (p : M) :
    globalDivergence g (V + W) p = globalDivergence g V p + globalDivergence g W p := by
  have hEnd : globalEndomorphism g (V + W) p = globalEndomorphism g V p + globalEndomorphism g W p := by
    apply LinearMap.ext
    intro v
    let U : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q := fun _ => v
    have h := basisGlobalCovariantDerivative_add_right g (Module.finBasis ℝ E) U V W p
      ((hV p).mdifferentiableAt (by simp)) ((hW p).mdifferentiableAt (by simp))
    rw [← globalEndomorphism_apply g U (V + W) p,
      ← globalEndomorphism_apply g U V p, ← globalEndomorphism_apply g U W p] at h
    simpa only [U, LinearMap.add_apply] using h
  unfold globalDivergence
  rw [hEnd, map_add]

set_option backward.isDefEq.respectTransparency false in
/-- The true trace product law with an actual constant scalar gives
divergence homogeneity without any assumed linear-divergence profile. -/
theorem globalDivergence_const_smul (c : ℝ)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun p => TotalSpace.mk' E p (V p))) (p : M) :
    globalDivergence g (fun q => c • V q) p = c * globalDivergence g V p := by
  have h := globalDivergence_smul g (fun _ : M => c) V p mdifferentiableAt_const
    ((hV p).mdifferentiableAt (by simp))
  change globalDivergence g (fun q => c • V q) p =
    c * globalDivergence g V p + scalarDifferential (E := E) (fun _ : M => c) p (V p) at h
  rw [scalarDifferential_const (E := E), zero_apply, add_zero] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Actual divergence of the genuine zero section vanishes. -/
theorem globalDivergence_zero (p : M) :
    globalDivergence g (fun q : M => (0 : TangentSpace (𝓘(ℝ, E)) q)) p = 0 := by
  let Z : SmoothTangentField (𝓘(ℝ, E)) M := 0
  have h := globalDivergence_const_smul g 0 Z Z.contMDiff p
  simpa only [zero_smul, zero_mul] using h

set_option backward.isDefEq.respectTransparency false in
/-- The actual constructed metric Laplacian annihilates constants. -/
theorem globalLaplacian_const (c : ℝ) (p : M) : globalLaplacian g (fun _ : M => c) p = 0 := by
  have hgrad : globalGradient g (fun _ : M => c) = (fun q : M => (0 : TangentSpace (𝓘(ℝ, E)) q)) :=
    funext (globalGradient_const g c)
  unfold globalLaplacian
  rw [hgrad]
  exact globalDivergence_zero g p

set_option backward.isDefEq.respectTransparency false in
/-- Actual gradient/divergence additivity give actual Laplacian additivity. -/
theorem globalLaplacian_add (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) (p : M) :
    globalLaplacian g (f + h) p = globalLaplacian g f p + globalLaplacian g h p := by
  have hgrad : globalGradient g (f + h) = globalGradient g f + globalGradient g h :=
    funext (globalGradient_add g f h hf hh)
  unfold globalLaplacian
  rw [hgrad]
  exact globalDivergence_add g (globalGradient g f) (globalGradient g h)
    (globalGradient_contMDiff g f hf) (globalGradient_contMDiff g h hh) p

set_option backward.isDefEq.respectTransparency false in
/-- Actual real homogeneity of the actual metric Laplacian. -/
theorem globalLaplacian_const_mul (c : ℝ) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (p : M) :
    globalLaplacian g (fun q => c * f q) p = c * globalLaplacian g f p := by
  have hgrad : globalGradient g (fun q => c * f q) = (fun q => c • globalGradient g f q) :=
    funext (globalGradient_const_mul g c f hf)
  unfold globalLaplacian
  rw [hgrad]
  exact globalDivergence_const_smul g c (globalGradient g f) (globalGradient_contMDiff g f hf) p

set_option backward.isDefEq.respectTransparency false in
/-- The actual constructed div-grad operator obeys its genuine scalar
product law, derived from the true gradient and connection trace laws. -/
theorem globalLaplacian_mul (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) (p : M) :
    globalLaplacian g (f * h) p = f p * globalLaplacian g h p + h p * globalLaplacian g f p +
      (2 : ℝ) * g.inner p (globalGradient g f p) (globalGradient g h p) := by
  have hgrad : globalGradient g (f * h) =
      (fun q => f q • globalGradient g h q) + (fun q => h q • globalGradient g f q) :=
    funext (globalGradient_mul g f h hf hh)
  have hgf := globalGradient_contMDiff g f hf
  have hgh := globalGradient_contMDiff g h hh
  have hfg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun q => TotalSpace.mk' E q (f q • globalGradient g h q)) := hf.smul_section hgh
  have hhg : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun q => TotalSpace.mk' E q (h q • globalGradient g f q)) := hh.smul_section hgf
  unfold globalLaplacian
  rw [hgrad, globalDivergence_add g
    (fun q => f q • globalGradient g h q) (fun q => h q • globalGradient g f q) hfg hhg p,
    globalDivergence_smul g f (globalGradient g h) p ((hf p).mdifferentiableAt (by simp))
      ((hgh p).mdifferentiableAt (by simp)),
    globalDivergence_smul g h (globalGradient g f) p ((hh p).mdifferentiableAt (by simp))
      ((hgf p).mdifferentiableAt (by simp))]
  rw [← globalGradient_pairing g f p ((hf p).mdifferentiableAt (by simp)) (globalGradient g h p),
    ← globalGradient_pairing g h p ((hh p).mdifferentiableAt (by simp)) (globalGradient g f p),
    g.symm p (globalGradient g h p) (globalGradient g f p)]
  ring


end NumStability.Geometry.Manifold.FiniteModelLaplacianCalculus
