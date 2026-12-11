import ComputationalMathematics.Geometry.Manifold.FiniteModelRiemannianLaplacian
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeMass
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Actual metric divergence and Laplacian identities for normalized volume

Normalization is the literal inverse total mass scaling of the existing
selected chart volume. Its positive finite mass
is derived from the genuine actual volume theorems, not supplied as a profile.
Actual integrability and Bochner integral scaling transfer genuine divergence
zero-integral/Green and Laplacian zero-integral/metric Green/Dirichlet/integral
symmetry to that SAME normalizedChartVolume. No alternate measure, normalization,
operator, IBP, integrability, energy or heat profile is introduced. Nonemptiness
is used for positive normalization; the original E norm/ChartedSpace and all
finite dimensions including zero are retained. Operator descent to the actual
dense L2 domain and heat-flow construction are separate downstream work.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal
namespace NumStability.Geometry.Manifold.FiniteModelNormalizedLaplacian

open RiemannianVolumeGluing RiemannianVolumeMass
open FiniteModelRiemannianDivergence FiniteModelDivergenceIntegration
open FiniteModelRiemannianGradient FiniteModelRiemannianLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
omit [BorelSpace M] in
/-- The actual normalized integral is literal inverse-mass scaling. This
Bochner identity requires no caller integrability or normalization law. -/
theorem normalized_integral_eq_mass_inv_mul (e : Module.Basis ι ℝ E) (f : M → ℝ) :
    (∫ p, f p ∂normalizedChartVolume g e) =
      (((selectedChartVolume g e) univ)⁻¹).toReal * (∫ p, f p ∂selectedChartVolume g e) := by
  rw [normalizedChartVolume, integral_smul_measure, smul_eq_mul]

variable [FiniteDimensional ℝ E] [Nonempty M]

/-- The actual selected volume has genuine positive finite mass, proved
from actual compact metric-chart volume and actual nonemptiness. -/
theorem selected_mass_pos_finite (e : Module.Basis ι ℝ E) :
    0 < (selectedChartVolume g e) univ ∧ (selectedChartVolume g e) univ < (⊤ : ℝ≥0∞) :=
  ⟨chartVolume_pos g e (selectedChartCover (E := E) (M := M)),
    chartVolume_finite g e (selectedChartCover (E := E) (M := M))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Genuine positive finite mass, not a measure profile, gives the exact
integrability equivalence between actual volume and its actual normalization. -/
theorem normalized_integrable_iff (e : Module.Basis ι ℝ E) (f : M → ℝ) :
    Integrable f (normalizedChartVolume g e) ↔ Integrable f (selectedChartVolume g e) := by
  obtain ⟨hpos, hfinite⟩ := selected_mass_pos_finite g e
  change Integrable f ((((selectedChartVolume g e) univ)⁻¹) • selectedChartVolume g e) ↔ _
  exact integrable_smul_measure (ENNReal.inv_ne_zero.2 hfinite.ne) (ENNReal.inv_ne_top.2 hpos.ne')

section IntegralOperators
variable [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Actual divergence retains derived integrability and zero integral for
the same actual normalized metric volume. -/
theorem normalizedDivergence_integrable_integral_zero (e : Module.Basis ι ℝ E)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun p => TotalSpace.mk' E p (V p))) :
    Integrable (globalDivergence g V) (normalizedChartVolume g e) ∧
      (∫ p, globalDivergence g V p ∂normalizedChartVolume g e) = 0 := by
  obtain ⟨hI, hzero⟩ := globalDivergence_integrable_integral_zero g e
    (selectedChartCover (E := E) (M := M)) V hV
  refine ⟨(normalized_integrable_iff g e _).2 hI, ?_⟩
  have hz : (∫ p, globalDivergence g V p ∂selectedChartVolume g e) = 0 := hzero
  rw [normalized_integral_eq_mass_inv_mul, hz, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Actual global Green transfers to the actual normalized measure, with
BOTH integrabilities derived from actual volume and genuine positive mass. -/
theorem normalized_integration_by_parts (e : Module.Basis ι ℝ E)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f)
    (V : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hV : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞ (fun p => TotalSpace.mk' E p (V p))) :
    Integrable (fun p => f p * globalDivergence g V p) (normalizedChartVolume g e) ∧
      Integrable (fun p => id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (V p)))
        (normalizedChartVolume g e) ∧
      (∫ p, f p * globalDivergence g V p ∂normalizedChartVolume g e) =
        -(∫ p, id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (V p))
          ∂normalizedChartVolume g e) := by
  obtain ⟨hIleft, hIright, hGreen⟩ := global_integration_by_parts g e
    (selectedChartCover (E := E) (M := M)) f hf V hV
  refine ⟨(normalized_integrable_iff g e _).2 hIleft,
    (normalized_integrable_iff g e _).2 hIright, ?_⟩
  have hG : (∫ p, f p * globalDivergence g V p ∂selectedChartVolume g e) =
      -(∫ p, id (α := ℝ) ((mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) f p : E →L[ℝ] ℝ) (V p))
        ∂selectedChartVolume g e) := hGreen
  rw [normalized_integral_eq_mass_inv_mul, normalized_integral_eq_mass_inv_mul, hG, mul_neg]

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized metric Laplacian is integrable with zero mean. -/
theorem normalizedLaplacian_integrable_integral_zero (e : Module.Basis ι ℝ E)
    (f : M → ℝ) (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) :
    Integrable (globalLaplacian g f) (normalizedChartVolume g e) ∧
      (∫ p, globalLaplacian g f p ∂normalizedChartVolume g e) = 0 := by
  obtain ⟨hI, hzero⟩ := globalLaplacian_integrable_integral_zero g e
    (selectedChartCover (E := E) (M := M)) f hf
  refine ⟨(normalized_integrable_iff g e _).2 hI, ?_⟩
  have hz : (∫ p, globalLaplacian g f p ∂selectedChartVolume g e) = 0 := hzero
  rw [normalized_integral_eq_mass_inv_mul, hz, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine metric Green for the actual original-model Laplacian and the
same normalized metric volume, with BOTH scalar integrabilities derived. -/
theorem normalizedLaplacian_green_identity (e : Module.Basis ι ℝ E) (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) :
    Integrable (fun p => f p * globalLaplacian g h p) (normalizedChartVolume g e) ∧
      Integrable (fun p => g.inner p (globalGradient g f p) (globalGradient g h p))
        (normalizedChartVolume g e) ∧
      (∫ p, f p * globalLaplacian g h p ∂normalizedChartVolume g e) =
        -(∫ p, g.inner p (globalGradient g f p) (globalGradient g h p) ∂normalizedChartVolume g e) := by
  obtain ⟨hIleft, hIright, hGreen⟩ := globalLaplacian_green_identity g e
    (selectedChartCover (E := E) (M := M)) f h hf hh
  refine ⟨(normalized_integrable_iff g e _).2 hIleft,
    (normalized_integrable_iff g e _).2 hIright, ?_⟩
  have hG : (∫ p, f p * globalLaplacian g h p ∂selectedChartVolume g e) =
      -(∫ p, g.inner p (globalGradient g f p) (globalGradient g h p) ∂selectedChartVolume g e) := hGreen
  rw [normalized_integral_eq_mass_inv_mul, normalized_integral_eq_mass_inv_mul, hG, mul_neg]

set_option backward.isDefEq.respectTransparency false in
/-- Actual normalized Green and genuine metric positivity give Dirichlet
and nonpositivity without an energy profile or operator-domain assumption. -/
theorem normalizedLaplacian_dirichlet_nonpos (e : Module.Basis ι ℝ E) (h : M → ℝ)
    (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) :
    Integrable (fun p => h p * globalLaplacian g h p) (normalizedChartVolume g e) ∧
      Integrable (fun p => g.inner p (globalGradient g h p) (globalGradient g h p))
        (normalizedChartVolume g e) ∧
      (∫ p, h p * globalLaplacian g h p ∂normalizedChartVolume g e) =
        -(∫ p, g.inner p (globalGradient g h p) (globalGradient g h p) ∂normalizedChartVolume g e) ∧
      (∫ p, h p * globalLaplacian g h p ∂normalizedChartVolume g e) ≤ 0 := by
  obtain ⟨hI, hE, hGreen⟩ := normalizedLaplacian_green_identity g e h h hh hh
  have hnonneg : 0 ≤ ∫ p, g.inner p (globalGradient g h p) (globalGradient g h p)
      ∂normalizedChartVolume g e := by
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
/-- Actual integral symmetry transfers by literal inverse-mass scaling,
with BOTH cross-integrability conclusions derived for the actual probability. -/
theorem normalizedLaplacian_integral_symm (e : Module.Basis ι ℝ E) (f h : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) (hh : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ h) :
    Integrable (fun p => f p * globalLaplacian g h p) (normalizedChartVolume g e) ∧
      Integrable (fun p => h p * globalLaplacian g f p) (normalizedChartVolume g e) ∧
      (∫ p, f p * globalLaplacian g h p ∂normalizedChartVolume g e) =
        (∫ p, h p * globalLaplacian g f p ∂normalizedChartVolume g e) := by
  obtain ⟨hIleft, hIright, hSym⟩ := globalLaplacian_integral_symm g e
    (selectedChartCover (E := E) (M := M)) f h hf hh
  refine ⟨(normalized_integrable_iff g e _).2 hIleft,
    (normalized_integrable_iff g e _).2 hIright, ?_⟩
  rw [normalized_integral_eq_mass_inv_mul, normalized_integral_eq_mass_inv_mul]
  exact congrArg (fun x : ℝ => (((selectedChartVolume g e) univ)⁻¹).toReal * x) hSym

end IntegralOperators


end NumStability.Geometry.Manifold.FiniteModelNormalizedLaplacian
