import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothTestWeakBochner
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Actual curvature control of the smooth gradient fourth moment

All norms, metric operators and normalized volume are unchanged.

For an actual smooth function bounded by R in absolute value, test the genuine
weighted Bochner identity with R²-f². Actual metric positivity, the actual
completed unit-Ricci lower constant, and the scalar square
(Gamma(f,f)+3*f*Delta(f))² give the fourth-moment bound. The sign of the Ricci
constant is unrestricted. No H², bounded-gradient, Gamma-L², graph-approximation
or Fisher estimate is supplied as a hypothesis. Compact smooth integrability
is derived. Dimension zero, disconnectedness and nonorientability are retained.

No closed-domain, reciprocal-heat, time-differentiation or LSI result is asserted.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace NumStability.Geometry.Manifold.RiemannianSmoothGradientFourthMoment

open SmoothScalarDensity FiniteModelMetricBochner FiniteModelNormalizedLaplacian
open FiniteModelRiemannianGradient FiniteModelRiemannianLaplacian
open FiniteModelLaplacianCalculus FiniteModelUnitTangentCompactness
open RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianSmoothTestWeakBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

omit [T2Space M] in
private theorem cint (F : M → ℝ) (hF : Continuous F) :
    Integrable F (normalizedChartVolume g e) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option backward.isDefEq.respectTransparency false in
/-- A genuine weighted Bochner test gives the fourth gradient moment with
an explicit numerical bound and the actual all-sign curvature constant. -/
theorem integral_gamma_sq_le_of_bound
    (f : scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hbound : ∀ p, |(f : M → ℝ) p| ≤ R) :
    (∫ p, (gamma g f f p) ^ 2 ∂normalizedChartVolume g e) ≤
      R ^ 2 * (11 * (∫ p, (globalLaplacian g f p) ^ 2 ∂normalizedChartVolume g e) +
        2 * |completedRicciLowerConstant g| *
          (∫ p, gamma g f f p ∂normalizedChartVolume g e)) := by
  let G : M → ℝ := gamma g f f
  let L : M → ℝ := globalLaplacian g f
  let c : ℝ := completedRicciLowerConstant g
  let h : scalarAlgebra (E := E) (M := M) := R ^ 2 • 1 - f * f
  have hv (p : M) : (h : M → ℝ) p = R ^ 2 - ((f : M → ℝ) p) ^ 2 := by
    change R ^ 2 * 1 - (f : M → ℝ) p * (f : M → ℝ) p = _
    ring
  have hsq (p : M) : ((f : M → ℝ) p) ^ 2 ≤ R ^ 2 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hbound p)
    have hp : 0 ≤ (R - (f : M → ℝ) p) * (R + (f : M → ℝ) p) :=
      mul_nonneg (sub_nonneg.mpr hhi) (by linarith only [hlo])
    nlinarith only [hp]
  have hh (p : M) : 0 ≤ (h : M → ℝ) p := by rw [hv]; exact sub_nonneg.mpr (hsq p)
  have hhR (p : M) : (h : M → ℝ) p ≤ R ^ 2 := by
    rw [hv]
    exact sub_le_self _ (sq_nonneg _)
  have hfun : (h : M → ℝ) = fun p => R ^ 2 + (-1) *
      ((f : M → ℝ) p * (f : M → ℝ) p) := by
    funext p
    rw [hv]
    ring
  have hneg : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p => (-1 : ℝ) * ((f : M → ℝ) p * (f : M → ℝ) p)) :=
    contMDiff_const.mul (f.property.mul f.property)
  have hLap (p : M) : globalLaplacian g h p =
      -2 * (f : M → ℝ) p * L p - 2 * G p := by
    rw [hfun]
    erw [globalLaplacian_add g (fun _ : M => R ^ 2)
      (fun p : M => (-1 : ℝ) * ((f : M → ℝ) p * (f : M → ℝ) p)) contMDiff_const hneg p]
    rw [globalLaplacian_const]
    erw [globalLaplacian_const_mul g (-1)
      (fun p : M => (f : M → ℝ) p * (f : M → ℝ) p) (f.property.mul f.property) p,
      globalLaplacian_mul g f f f.property f.property p]
    dsimp only [L, G, gamma]
    ring
  have hPair (p : M) : gamma g h f p = -2 * (f : M → ℝ) p * G p := by
    unfold gamma
    rw [hfun]
    erw [globalGradient_add g (fun _ : M => R ^ 2)
      (fun p : M => (-1 : ℝ) * ((f : M → ℝ) p * (f : M → ℝ) p)) contMDiff_const hneg p]
    rw [globalGradient_const]
    erw [globalGradient_const_mul g (-1)
      (fun p : M => (f : M → ℝ) p * (f : M → ℝ) p) (f.property.mul f.property) p,
      globalGradient_mul g f f f.property f.property p]
    simp only [zero_add, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    dsimp only [G, gamma]
    ring
  have hG : Continuous G :=
    (gamma_contMDiff g ⟨(f : M → ℝ), f.property⟩ ⟨(f : M → ℝ), f.property⟩).continuous
  have hL : Continuous L := (globalLaplacian_contMDiff g f f.property).continuous
  have hf : Continuous (f : M → ℝ) := (f : C(M, ℝ)).continuous
  have hhc : Continuous (h : M → ℝ) := (h : C(M, ℝ)).continuous
  have hGn (p : M) : 0 ≤ G p := by
    dsimp only [G, gamma]
    by_cases hz : globalGradient g (f : M → ℝ) p = 0
    · simp only [hz, map_zero]
      exact le_rfl
    · exact (g.pos p _ hz).le
  have hGI : Integrable G (normalizedChartVolume g e) := cint g e G hG
  have hG2I : Integrable (fun p => G p ^ 2) (normalizedChartVolume g e) :=
    cint g e _ (hG.pow 2)
  have hL2I : Integrable (fun p => L p ^ 2) (normalizedChartVolume g e) :=
    cint g e _ (hL.pow 2)
  have hhGI : Integrable (fun p => (h : M → ℝ) p * G p) (normalizedChartVolume g e) :=
    cint g e _ (hhc.mul hG)
  have hG2c : Continuous (gamma2 g f) := by
    have hq := gamma_contMDiff g
      (⟨(f : M → ℝ), f.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
      (⟨(f : M → ℝ), f.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    have hlf := globalLaplacian_contMDiff g f f.property
    have hx := gamma_contMDiff g
      (⟨(f : M → ℝ), f.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
      (⟨globalLaplacian g f, hlf⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    exact (continuous_const.mul (globalLaplacian_contMDiff g _ hq).continuous).sub hx.continuous
  have hhG2I : Integrable (fun p => (h : M → ℝ) p * gamma2 g f p)
      (normalizedChartVolume g e) := cint g e _ (hhc.mul hG2c)
  have hcurv : c * (∫ p, (h : M → ℝ) p * G p ∂normalizedChartVolume g e) ≤
      ∫ p, (h : M → ℝ) p * gamma2 g f p ∂normalizedChartVolume g e := by
    rw [← integral_const_mul]
    apply integral_mono (hhGI.const_mul c) hhG2I
    intro p
    have hp := gamma2_ge_completedRicci_mul_gamma g
      (⟨(f : M → ℝ), f.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞) p
    change c * G p ≤ gamma2 g (f : M → ℝ) p at hp
    calc
      c * ((h : M → ℝ) p * G p) = (h : M → ℝ) p * (c * G p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (hh p)
  let P : M → ℝ := fun p => -G p ^ 2 - 3 * (f : M → ℝ) p * L p * G p +
    (h : M → ℝ) p * L p ^ 2
  let U : M → ℝ := fun p => (-1 / 2 : ℝ) * G p ^ 2 +
    ((11 / 2 : ℝ) * R ^ 2) * L p ^ 2 + (|c| * R ^ 2) * G p
  have hPI : Integrable P (normalizedChartVolume g e) := cint g e _ (by dsimp [P]; fun_prop)
  have hUI : Integrable U (normalizedChartVolume g e) := cint g e _ (by dsimp [U]; fun_prop)
  have hExact : (∫ p, (h : M → ℝ) p * gamma2 g f p ∂normalizedChartVolume g e) =
      ∫ p, P p ∂normalizedChartVolume g e := by
    rw [integral_weight_mul_gamma2_eq g e h f]
    have hI0 : Integrable (fun p => globalLaplacian g h p * G p)
        (normalizedChartVolume g e) := cint g e _
      ((globalLaplacian_contMDiff g h h.property).continuous.mul hG)
    have hI1 : Integrable (fun p => (h : M → ℝ) p * L p ^ 2)
        (normalizedChartVolume g e) := cint g e _ (hhc.mul (hL.pow 2))
    have hI2 : Integrable (fun p => L p * gamma g h f p)
        (normalizedChartVolume g e) := cint g e _ (hL.mul
      (gamma_contMDiff g ⟨(h : M → ℝ), h.property⟩ ⟨(f : M → ℝ), f.property⟩).continuous)
    rw [← integral_const_mul]
    erw [← integral_add (hI0.const_mul (1 / 2 : ℝ)) hI1,
      ← integral_add ((hI0.const_mul (1 / 2 : ℝ)).add hI1) hI2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change (1 / 2 : ℝ) * (globalLaplacian g h p * G p) +
        (h : M → ℝ) p * L p ^ 2 + L p * gamma g h f p = P p
      rw [hLap, hPair]
      dsimp only [P]
      ring
  have hmajor (p : M) : P p - c * ((h : M → ℝ) p * G p) ≤ U p := by
    have hy : -3 * (f : M → ℝ) p * L p * G p ≤
        (1 / 2 : ℝ) * G p ^ 2 + ((9 / 2 : ℝ) * R ^ 2) * L p ^ 2 := by
      have hb := mul_le_mul_of_nonneg_right (hsq p) (sq_nonneg (L p))
      nlinarith only [sq_nonneg (G p + 3 * (f : M → ℝ) p * L p), hb]
    have hw := mul_le_mul_of_nonneg_right (hhR p) (sq_nonneg (L p))
    have hc1 := mul_le_mul_of_nonneg_right (neg_le_abs c) (mul_nonneg (hh p) (hGn p))
    have hc2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hhR p) (hGn p)) (abs_nonneg c)
    dsimp only [P, U]
    nlinarith only [hy, hw, hc1, hc2]
  have hnonneg : 0 ≤ ∫ p, P p - c * ((h : M → ℝ) p * G p)
      ∂normalizedChartVolume g e := by
    rw [integral_sub hPI (hhGI.const_mul c), integral_const_mul, ← hExact]
    exact sub_nonneg.mpr hcurv
  have hupper := integral_mono (hPI.sub (hhGI.const_mul c)) hUI hmajor
  have hnonnegU : 0 ≤ ∫ p, U p ∂normalizedChartVolume g e := hnonneg.trans hupper
  have hUint : (∫ p, U p ∂normalizedChartVolume g e) =
      (-1 / 2 : ℝ) * (∫ p, G p ^ 2 ∂normalizedChartVolume g e) +
        ((11 / 2 : ℝ) * R ^ 2) * (∫ p, L p ^ 2 ∂normalizedChartVolume g e) +
        (|c| * R ^ 2) * (∫ p, G p ∂normalizedChartVolume g e) := by
    dsimp only [U]
    erw [integral_add ((hG2I.const_mul (-1 / 2 : ℝ)).add
      (hL2I.const_mul ((11 / 2 : ℝ) * R ^ 2))) (hGI.const_mul (|c| * R ^ 2)),
      integral_add (hG2I.const_mul (-1 / 2 : ℝ)) (hL2I.const_mul ((11 / 2 : ℝ) * R ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hUint] at hnonnegU
  change (∫ p, G p ^ 2 ∂normalizedChartVolume g e) ≤
    R ^ 2 * (11 * (∫ p, L p ^ 2 ∂normalizedChartVolume g e) +
      2 * |c| * (∫ p, G p ∂normalizedChartVolume g e))
  nlinarith only [hnonnegU]

end NumStability.Geometry.Manifold.RiemannianSmoothGradientFourthMoment
