import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianGradient
import ComputationalMathematics.Geometry.Manifold.FiniteModelDivergenceIntegration
import ComputationalMathematics.Analysis.Geometry.CoordinateLaplacianGreen

/-!
# Actual original-model metric Laplacian and integral energy identities

The actual original-E Laplacian is
literally the actual canonical metric connection divergence of the actual
inverse-Gram gradient. Genuine any-basis readout and whole-target derivative
germs identify the actual coordinate Laplacian in every chart and finite basis.
The actual original-model global Green theorem gives both scalar integrability
conclusions, the true metric Dirichlet identity/nonpositivity and integral
symmetry against the SAME actual chartVolume. No Laplacian, gradient, covariance,
IBP, energy, heat or concentration profile is supplied. Original E norms,
ChartedSpace E M and every finite endpoint including zero are unchanged. This
does not construct an unbounded selfadjoint realization or heat flow. Accepted
Pi modules, canonical distance and Source claims remain untouched.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace NumStability.Geometry.Manifold.FiniteModelRiemannianLaplacian

open FiniteModelRiemannianGradient FiniteModelRiemannianDivergence FiniteModelDivergenceIntegration
open BasisChartCoordinates BasisChartDifferentialTransport RiemannianVolumeGluing
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateCovariantDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The actual original-model canonical trace divergence of the actual
original-model metric gradient, not a separate operator oracle. -/
def globalLaplacian (f : M → ℝ) (p : M) : ℝ :=
  globalDivergence g (globalGradient g f) p

section BasisFormula
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual basis-coordinate field of the actual global gradient equals
the true inverse-Gram coordinate gradient on the genuine basis target. -/
theorem basisCoordinateField_globalGradient (e : Module.Basis ι ℝ E) (a : M) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (z : ι → ℝ) (hz : z ∈ basisChartTarget e a) :
    basisCoordinateField e a (globalGradient g f) z =
      metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f) z := by
  have hp : basisInverseChart e a z ∈ (chartAt E a).source := (chartAt E a).map_target hz
  have hpoint : e.equivFunL ((chartAt E a) (basisInverseChart e a z)) = z := by
    change e.equivFunL ((chartAt E a) ((chartAt E a).symm (e.equivFunL.symm z))) = z
    rw [(chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]
  change basisReadout e a (basisInverseChart e a z)
    (globalGradient g f (basisInverseChart e a z)) = _
  rw [globalGradient_basisReadout g e a _ hp f ((hf _).mdifferentiableAt (by simp)), hpoint]

set_option backward.isDefEq.respectTransparency false in
/-- Every genuine finite model basis and actual chart computes the literal
actual coordinate metric Laplacian. The field derivative is identified by
actual neighborhood equality on the open basis chart target. -/
theorem globalLaplacian_eq_basisChart (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    globalLaplacian g f p =
      NumStability.Analysis.Geometry.CoordinateLaplacianGreen.metricLaplacian
        (basisCoordinateMetric g e a) (basisCoordinateFunction e a f)
          (e.equivFunL ((chartAt E a) p)) := by
  have hz : e.equivFunL ((chartAt E a) p) ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) p)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source hp
  have hcoordinate : basisCoordinateField e a (globalGradient g f) =ᶠ[
      𝓝 (e.equivFunL ((chartAt E a) p))]
        metricGradient (basisCoordinateMetric g e a) (basisCoordinateFunction e a f) := by
    filter_upwards [(basisChartTarget_isOpen e a).mem_nhds hz] with z hz
    exact basisCoordinateField_globalGradient g e a f hf z hz
  unfold globalLaplacian
  rw [globalDivergence_eq_basisChart g e a p hp (globalGradient g f)
    (((globalGradient_contMDiff g f hf) p).mdifferentiableAt (by simp))]
  unfold NumStability.Analysis.Geometry.CoordinateLaplacianGreen.metricLaplacian
    covariantDivergence covariantEndomorphism
  rw [hcoordinate.fderiv_eq, hcoordinate.self_of_nhds]

end BasisFormula

set_option backward.isDefEq.respectTransparency false in
/-- Actual gradient and actual trace regularity give genuine smoothness of
the actual original-model metric Laplacian on actual smooth functions. -/
theorem globalLaplacian_contMDiff (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (globalLaplacian g f) :=
  globalDivergence_contMDiff g (globalGradient g f) (globalGradient_contMDiff g f hf)

section CompactVolume
variable [T2Space M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- Actual original-model divergence integration gives integrability and
zero total Laplacian integral for the actual metric volume in ANY basis. -/
theorem globalLaplacian_integrable_integral_zero (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    Integrable (globalLaplacian g f) (chartVolume g e C) ∧
      (∫ p, globalLaplacian g f p ∂chartVolume g e C) = 0 :=
  globalDivergence_integrable_integral_zero g e C (globalGradient g f)
    (globalGradient_contMDiff g f hf)

set_option backward.isDefEq.respectTransparency false in
/-- Genuine original-model Green and actual gradient duality give true
metric-gradient Green, deriving BOTH scalar integrabilities. -/
theorem globalLaplacian_green_identity (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) :
    Integrable (fun p => f p * globalLaplacian g h p) (chartVolume g e C) ∧
      Integrable (fun p => g.inner p (globalGradient g f p) (globalGradient g h p)) (chartVolume g e C) ∧
      (∫ p, f p * globalLaplacian g h p ∂chartVolume g e C) =
        -(∫ p, g.inner p (globalGradient g f p) (globalGradient g h p) ∂chartVolume g e C) := by
  obtain ⟨hIleft, hIright, hGreen⟩ := global_integration_by_parts g e C f hf
    (globalGradient g h) (globalGradient_contMDiff g h hh)
  have hpair : (fun p => g.inner p (globalGradient g f p) (globalGradient g h p)) =ᵐ[chartVolume g e C]
      (fun p => id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (globalGradient g h p))) :=
    Eventually.of_forall (fun p => globalGradient_pairing g f p
      ((hf p).mdifferentiableAt (by simp)) (globalGradient g h p))
  exact ⟨hIleft, hIright.congr hpair.symm,
    hGreen.trans (congrArg Neg.neg (integral_congr_ae hpair.symm))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual positive metric energy and true Green imply Dirichlet and
nonpositivity for the actual original-model Laplacian. -/
theorem globalLaplacian_dirichlet_nonpos (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (h : M → ℝ)
    (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) :
    Integrable (fun p => h p * globalLaplacian g h p) (chartVolume g e C) ∧
      Integrable (fun p => g.inner p (globalGradient g h p) (globalGradient g h p)) (chartVolume g e C) ∧
      (∫ p, h p * globalLaplacian g h p ∂chartVolume g e C) =
        -(∫ p, g.inner p (globalGradient g h p) (globalGradient g h p) ∂chartVolume g e C) ∧
      (∫ p, h p * globalLaplacian g h p ∂chartVolume g e C) ≤ 0 := by
  obtain ⟨hI, hE, hGreen⟩ := globalLaplacian_green_identity g e C h h hh hh
  have hnonneg : 0 ≤ ∫ p, g.inner p (globalGradient g h p) (globalGradient g h p) ∂chartVolume g e C := by
    apply integral_nonneg
    intro p
    by_cases hz : globalGradient g h p = 0
    · simp only [hz, map_zero]
      change (0 : ℝ) ≤ 0
      exact le_rfl
    · exact (g.pos p _ hz).le
  refine ⟨hI, hE, hGreen, ?_⟩
  rw [hGreen]
  exact neg_nonpos.mpr hnonneg

set_option backward.isDefEq.respectTransparency false in
/-- Actual metric symmetry and actual Green give integral symmetry of the
actual original-model Laplacian, with BOTH cross-integrabilities derived. -/
theorem globalLaplacian_integral_symm (e : Module.Basis ι ℝ E)
    (C : FiniteChartCover (E := E) (M := M)) (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) :
    Integrable (fun p => f p * globalLaplacian g h p) (chartVolume g e C) ∧
      Integrable (fun p => h p * globalLaplacian g f p) (chartVolume g e C) ∧
      (∫ p, f p * globalLaplacian g h p ∂chartVolume g e C) =
        (∫ p, h p * globalLaplacian g f p ∂chartVolume g e C) := by
  obtain ⟨hIf, _, hF⟩ := globalLaplacian_green_identity g e C f h hf hh
  obtain ⟨hIh, _, hH⟩ := globalLaplacian_green_identity g e C h f hh hf
  refine ⟨hIf, hIh, ?_⟩
  rw [hF, hH]
  exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall (fun p => g.symm p _ _)))

end CompactVolume


end NumStability.Geometry.Manifold.FiniteModelRiemannianLaplacian
