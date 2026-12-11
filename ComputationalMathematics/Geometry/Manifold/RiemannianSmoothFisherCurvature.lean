import ComputationalMathematics.Geometry.Manifold.RiemannianWeightedBochner
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothTestWeakBochner
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothContractionEnergy
import ComputationalMathematics.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions

/-!
# Actual smooth positive-state Fisher curvature inequality

Actual scalar logarithm germs, the existing metric chain
rule and genuine weighted Bochner give the exact Fisher curvature expression.
All operators, norms, measures and the all-sign completed Ricci constant are
the original objects; no Fisher or curvature evolution profile is supplied.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff

namespace NumStability.Geometry.Manifold.RiemannianSmoothFisherCurvature

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianSmoothContractionEnergy RiemannianWeightedBochner RiemannianSmoothTestWeakBochner
open FiniteModelRiemannianGradient FiniteModelGradientComposition FiniteModelRiemannianLaplacian
open FiniteModelLaplacianComposition FiniteModelLaplacianCalculus FiniteModelMetricBochner
open FiniteModelUnitTangentCompactness
open NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

private def smoothLog (a b : ℝ) (ha : 0 < a)
    (u : scalarAlgebra (E := E) (M := M)) : scalarAlgebra (E := E) (M := M) :=
  smoothComposition (logExtension a b) (logExtension_contDiff ha) u

omit [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- True scalar germs and the actual metric gradient chain give the literal
logarithmic Gamma at every interval point, including both endpoints. -/
theorem smooth_logarithm_gamma (u : scalarAlgebra (E := E) (M := M))
    (a b : ℝ) (ha : 0 < a) (hu : ∀ p, (u : M → ℝ) p ∈ Icc a b) (p : M) :
    gamma g (smoothComposition (logExtension a b) (logExtension_contDiff ha) u)
      (smoothComposition (logExtension a b) (logExtension_contDiff ha) u) p =
      gamma g u u p / (u : M → ℝ) p ^ 2 := by
  have hG : globalGradient g (smoothLog a b ha u : M → ℝ) p =
      ((u : M → ℝ) p)⁻¹ • globalGradient g (u : M → ℝ) p := by
    change globalGradient g (logExtension a b ∘ (u : M → ℝ)) p = _
    rw [globalGradient_comp g (logExtension a b) (logExtension_contDiff ha) (u : M → ℝ) u.property p,
      deriv_logExtension ha (hu p)]
  change g.inner p (globalGradient g (smoothLog a b ha u : M → ℝ) p)
    (globalGradient g (smoothLog a b ha u : M → ℝ) p) = _
  rw [hG]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change _ = g.inner p (globalGradient g (u : M → ℝ) p) (globalGradient g (u : M → ℝ) p) / _
  simp only [div_eq_mul_inv]
  ring

omit [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- The actual second-order metric chain rule and genuine logarithm germ
give the literal Laplacian formula on every bounded positive smooth state. -/
theorem smooth_logarithm_laplacian (u : scalarAlgebra (E := E) (M := M))
    (a b : ℝ) (ha : 0 < a) (hu : ∀ p, (u : M → ℝ) p ∈ Icc a b) (p : M) :
    globalLaplacian g (smoothComposition (logExtension a b) (logExtension_contDiff ha) u) p =
      globalLaplacian g u p / (u : M → ℝ) p - gamma g u u p / (u : M → ℝ) p ^ 2 := by
  have hsecond : deriv (deriv (logExtension a b)) ((u : M → ℝ) p) =
      -(((u : M → ℝ) p) ^ 2)⁻¹ := by
    rw [(logExtension_germ ha (hu p)).deriv.deriv_eq, Real.deriv_log', deriv_inv]
  change globalLaplacian g (logExtension a b ∘ (u : M → ℝ)) p = _
  rw [globalLaplacian_comp g (logExtension a b) (logExtension_contDiff ha) (u : M → ℝ) u.property p,
    deriv_logExtension ha (hu p), hsecond]
  change ((u : M → ℝ) p)⁻¹ * globalLaplacian g u p +
    -(((u : M → ℝ) p) ^ 2)⁻¹ * gamma g u u p = _
  simp only [div_eq_mul_inv]
  ring

omit [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
private theorem gamma_log_right (u : scalarAlgebra (E := E) (M := M))
    (a b : ℝ) (ha : 0 < a) (hu : ∀ p, (u : M → ℝ) p ∈ Icc a b) (p : M) :
    gamma g u (smoothLog a b ha u) p = gamma g u u p / (u : M → ℝ) p := by
  change g.inner p (globalGradient g (u : M → ℝ) p)
    (globalGradient g (logExtension a b ∘ (u : M → ℝ)) p) = _
  rw [globalGradient_comp g (logExtension a b) (logExtension_contDiff ha) (u : M → ℝ) u.property p,
    deriv_logExtension ha (hu p)]
  simp only [map_smul, smul_eq_mul, div_eq_mul_inv]
  change ((u : M → ℝ) p)⁻¹ * gamma g u u p = gamma g u u p * ((u : M → ℝ) p)⁻¹
  ring

omit [T2Space M] in
private theorem cint (F : M → ℝ) (hF : Continuous F) :
    Integrable F (normalizedChartVolume g e) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Actual weighted Bochner applied to log(u), tested against u, cancels all
Gamma-squared terms and gives the exact Fisher curvature expression. -/
theorem smooth_logarithm_fisher_curvature (u : scalarAlgebra (E := E) (M := M))
    (a b : ℝ) (ha : 0 < a) (hu : ∀ p, (u : M → ℝ) p ∈ Icc a b) :
    completedRicciLowerConstant g *
      (∫ p, gamma g u u p / (u : M → ℝ) p ∂normalizedChartVolume g e) ≤
      (∫ p, (globalLaplacian g u p) ^ 2 / (u : M → ℝ) p ∂normalizedChartVolume g e) -
        (1 / 2 : ℝ) * (∫ p, globalLaplacian g u p * gamma g u u p /
          (u : M → ℝ) p ^ 2 ∂normalizedChartVolume g e) := by
  let v := smoothLog a b ha u
  have hup (p : M) : 0 < (u : M → ℝ) p := ha.trans_le (hu p).1
  have hexp (p : M) : Real.exp ((v : M → ℝ) p) = (u : M → ℝ) p := by
    change Real.exp (logExtension a b ((u : M → ℝ) p)) = _
    rw [(logExtension_germ ha (hu p)).eq_of_nhds, Real.exp_log (hup p)]
  have hg (p : M) : gamma g v v p = gamma g u u p / (u : M → ℝ) p ^ 2 :=
    smooth_logarithm_gamma g u a b ha hu p
  have hl (p : M) : globalLaplacian g v p = globalLaplacian g u p / (u : M → ℝ) p -
      gamma g u u p / (u : M → ℝ) p ^ 2 := smooth_logarithm_laplacian g u a b ha hu p
  have hc (p : M) : gamma g u v p = gamma g u u p / (u : M → ℝ) p :=
    gamma_log_right g u a b ha hu p
  have lower := completedRicci_mul_integral_exp_gamma_le g e
    (⟨(v : M → ℝ), v.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
  change completedRicciLowerConstant g *
    (∫ p, Real.exp ((v : M → ℝ) p) * gamma g v v p ∂normalizedChartVolume g e) ≤
      ∫ p, Real.exp ((v : M → ℝ) p) * gamma2 g v p ∂normalizedChartVolume g e at lower
  simp_rw [hexp] at lower
  have hleft : (∫ p, (u : M → ℝ) p * gamma g v v p ∂normalizedChartVolume g e) =
      ∫ p, gamma g u u p / (u : M → ℝ) p ∂normalizedChartVolume g e := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change (u : M → ℝ) p * gamma g v v p = gamma g u u p / (u : M → ℝ) p
      rw [hg]
      field_simp [(hup p).ne']
  have hz : Continuous (globalLaplacian g (u : M → ℝ)) :=
    (globalLaplacian_contMDiff g (u : M → ℝ) u.property).continuous
  have hvz : Continuous (globalLaplacian g (v : M → ℝ)) :=
    (globalLaplacian_contMDiff g (v : M → ℝ) v.property).continuous
  have hgg : Continuous (gamma g u u) := (gamma_contMDiff g
    (⟨(u : M → ℝ), u.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (⟨(u : M → ℝ), u.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)).continuous
  have hgv : Continuous (gamma g v v) := (gamma_contMDiff g
    (⟨(v : M → ℝ), v.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (⟨(v : M → ℝ), v.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)).continuous
  have hcross : Continuous (gamma g u v) := (gamma_contMDiff g
    (⟨(u : M → ℝ), u.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (⟨(v : M → ℝ), v.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)).continuous
  have hi₁ : Integrable (fun p => globalLaplacian g u p * gamma g v v p) (normalizedChartVolume g e) :=
    cint g e _ (hz.mul hgv)
  have hi₂ : Integrable (fun p => (u : M → ℝ) p * (globalLaplacian g v p)^2) (normalizedChartVolume g e) :=
    cint g e _ ((u : C(M, ℝ)).continuous.mul (hvz.pow 2))
  have hi₃ : Integrable (fun p => globalLaplacian g v p * gamma g u v p) (normalizedChartVolume g e) :=
    cint g e _ (hvz.mul hcross)
  have hiA : Integrable (fun p => (globalLaplacian g u p)^2 / (u : M → ℝ) p) (normalizedChartVolume g e) :=
    cint g e _ ((hz.pow 2).div (u : C(M, ℝ)).continuous (fun p => (hup p).ne'))
  have hiB : Integrable (fun p => globalLaplacian g u p * gamma g u u p / (u : M → ℝ) p^2)
      (normalizedChartVolume g e) := cint g e _ ((hz.mul hgg).div ((u : C(M, ℝ)).continuous.pow 2)
        (fun p => pow_ne_zero 2 (hup p).ne'))
  have hpoint (p : M) :
      (1 / 2 : ℝ) * (globalLaplacian g u p * gamma g v v p) +
        (u : M → ℝ) p * (globalLaplacian g v p) ^ 2 +
        globalLaplacian g v p * gamma g u v p =
      (globalLaplacian g u p) ^ 2 / (u : M → ℝ) p -
        (1 / 2 : ℝ) * (globalLaplacian g u p * gamma g u u p / (u : M → ℝ) p ^ 2) := by
    rw [hg, hl, hc]
    field_simp [(hup p).ne']
    ring
  have hi₁₂ : Integrable (fun p => (1 / 2 : ℝ) * (globalLaplacian g u p * gamma g v v p) +
      (u : M → ℝ) p * (globalLaplacian g v p)^2) (normalizedChartVolume g e) :=
    (hi₁.const_mul (1 / 2 : ℝ)).add hi₂
  have hright : (∫ p, (u : M → ℝ) p * gamma2 g v p ∂normalizedChartVolume g e) =
      (∫ p, (globalLaplacian g u p) ^ 2 / (u : M → ℝ) p ∂normalizedChartVolume g e) -
        (1 / 2 : ℝ) * (∫ p, globalLaplacian g u p * gamma g u u p /
          (u : M → ℝ) p ^ 2 ∂normalizedChartVolume g e) := by
    rw [integral_weight_mul_gamma2_eq g e u v]
    rw [← integral_const_mul, ← integral_add (hi₁.const_mul (1 / 2 : ℝ)) hi₂,
      ← integral_add hi₁₂ hi₃]
    rw [integral_congr_ae (Eventually.of_forall hpoint)]
    rw [integral_sub hiA (hiB.const_mul (1 / 2 : ℝ)), integral_const_mul]
  rwa [hleft, hright] at lower

end NumStability.Geometry.Manifold.RiemannianSmoothFisherCurvature
