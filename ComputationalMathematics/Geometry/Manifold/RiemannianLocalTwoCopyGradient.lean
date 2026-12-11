import ComputationalMathematics.Geometry.Manifold.RiemannianChartBoxComparison
import ComputationalMathematics.Geometry.Manifold.RiemannianNormalizedChartTransport
import ComputationalMathematics.MeasureTheory.BoundedDensityComparison

/-!
# Actual local normalized-volume oscillation controlled by global gradient energy

Local coordinate estimates are transported to the actual canonical normalized
Riemannian volume. The constructions use the original finite model, its actual
basis charts and the actual square-root-determinant density.

The actual canonical normalized volume restricted to a compact basis-chart
box is proved equal to the genuine inverse-chart map of the literal normalized
weighted coordinate restriction. Supported inverse-chart measurability is
proved; arbitrary chart inverse values outside their target are never assumed
measurable or smooth. Actual bounded-density estimates and the actual chart-box
producer yield one fixed compact neighborhood of each point with positive mass
and a finite oscillation constant INDEPENDENT of the smooth scalar input. The
right-hand side is actual GLOBAL normalized metric gradient energy. Every
measurability, integrability and mass assertion is derived. No local/global
Poincare, kernel, comparison, extension or measure-law callback is supplied.
Original finite E/Pi/tangent norms and nonorientable/zero-dimensional cases stay
unchanged. Passage through the energy completion and connected gluing remain later.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix
namespace NumStability.Geometry.Manifold.RiemannianLocalTwoCopyGradient

open RiemannianVolumeGluing RiemannianVolumeMass FiniteBasisChartMeasure
open BasisChartCoordinates BasisChartDifferentialTransport MetricChartDensity
open RiemannianChartBoxComparison RiemannianNormalizedChartTransport
open RiemannianSmoothFieldHilbert FiniteModelRiemannianGradient FiniteBoxGradientEstimate
open NumStability.MeasureTheory.BoundedDensityComparison
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

omit [MeasurableSpace E] [BorelSpace E] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem chart_inverse_readout (e : Module.Basis (Fin n) ℝ E) (a : M)
    (z : Fin n → ℝ) (hz : z ∈ basisChartTarget e a) :
    e.equivFunL ((chartAt E a) (basisInverseChart e a z)) = z := by
  simp only [basisInverseChart, Function.comp_apply,
    (chartAt E a).right_inv hz, e.equivFunL.apply_symm_apply]

omit [MeasurableSpace E] [BorelSpace E] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem inverse_continuousOn (e : Module.Basis (Fin n) ℝ E) (a : M) :
    ContinuousOn (basisInverseChart e a) (basisChartTarget e a) :=
  (chartAt E a).symm.continuousOn.comp e.equivFunL.symm.continuous.continuousOn (fun _ hz => hz)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inverse_weighted_aemeasurable (e : Module.Basis (Fin n) ℝ E) (a : M)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) (hBT : B ⊆ basisChartTarget e a) :
    AEMeasurable (basisInverseChart e a)
      ((volume.restrict B).withDensity (fun z => ENNReal.ofReal (basisDensity g e a z))) := by
  have h : AEMeasurable (basisInverseChart e a) (volume.restrict B) :=
    ((inverse_continuousOn e a).mono hBT).aemeasurable hB
  exact ⟨h.mk (basisInverseChart e a), h.measurable_mk,
    h.ae_eq_mk.filter_mono (withDensity_absolutelyContinuous _ _).ae_le⟩

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E] in
private theorem density_continuousOn (e : Module.Basis (Fin n) ℝ E) (a : M) :
    ContinuousOn (basisDensity g e a) (basisChartTarget e a) :=
  (coordinateDensity_continuousOn g e a).comp e.equivFunL.symm.continuous.continuousOn (fun _ hz => hz)

variable [T2Space M] [CompactSpace M]

/-- Actual compactness gives measurability of the inverse chart image and
actual chart restriction transport; the literal normalization is retained. -/
theorem normalizedVolume_restrict_basis_box (e : Module.Basis (Fin n) ℝ E) (a : M)
    (B : Set (Fin n → ℝ)) (hB : IsCompact B) (hBT : B ⊆ basisChartTarget e a) :
    (normalizedChartVolume g e).restrict (basisInverseChart e a '' B) =
      ((selectedChartVolume g e) univ)⁻¹ • Measure.map (basisInverseChart e a)
        ((volume.restrict B).withDensity (fun z => ENNReal.ofReal (basisDensity g e a z))) := by
  let T := basisChartTarget e a
  let F := basisInverseChart e a
  let ρ := basisDensity g e a
  let K := F '' B
  have hK : IsCompact K := hB.image_of_continuousOn ((inverse_continuousOn e a).mono hBT)
  have hKS : K ⊆ (chartAt E a).source := by
    rintro p ⟨z, hz, rfl⟩
    exact (chartAt E a).map_target (hBT hz)
  have hi : AEMeasurable F (volume.restrict T) :=
    (inverse_continuousOn e a).aemeasurable (basisChartTarget_isOpen e a).measurableSet
  have hiw : AEMeasurable F ((volume.restrict T).withDensity (fun z => ENNReal.ofReal (ρ z))) :=
    inverse_weighted_aemeasurable g e a T (basisChartTarget_isOpen e a).measurableSet Subset.rfl
  have hset : (F ⁻¹' K) ∩ T = B := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwe⟩ := hz.1
      have h := congrArg (fun p : M => e.equivFunL ((chartAt E a) p)) hwe
      change e.equivFunL ((chartAt E a) (basisInverseChart e a w)) =
        e.equivFunL ((chartAt E a) (basisInverseChart e a z)) at h
      rw [chart_inverse_readout e a w (hBT hw), chart_inverse_readout e a z hz.2] at h
      exact h ▸ hw
    · intro hz
      exact ⟨⟨z, hz, rfl⟩, hBT hz⟩
  have hnull : NullMeasurableSet (F ⁻¹' K) (volume.restrict T) :=
    hi.nullMeasurableSet_preimage hK.measurableSet
  calc
    _ = ((normalizedChartVolume g e).restrict (chartAt E a).source).restrict K :=
      (Measure.restrict_restrict_of_subset hKS).symm
    _ = (((selectedChartVolume g e) univ)⁻¹ •
        Measure.map F ((volume.restrict T).withDensity (fun z => ENNReal.ofReal (ρ z)))).restrict K := by
      rw [normalizedVolume_restrict_chart_eq_basisMap g e a,
        metricCoordinateMeasure_eq_volumeDensity]
      rfl
    _ = ((selectedChartVolume g e) univ)⁻¹ •
        Measure.map F (((volume.restrict T).withDensity
          (fun z => ENNReal.ofReal (ρ z))).restrict (F ⁻¹' K)) := by
      rw [Measure.restrict_smul, Measure.restrict_map_of_aemeasurable hiw hK.measurableSet]
    _ = _ := by
      rw [restrict_withDensity', Measure.restrict_restrict₀ hnull, hset]

/-- Genuine actual local integral transport for any continuous scalar, with
no integrability or law premise beyond ordinary continuity. -/
theorem normalizedVolume_restrict_basis_box_integral
    (e : Module.Basis (Fin n) ℝ E) (a : M) (B : Set (Fin n → ℝ))
    (hB : IsCompact B) (hBT : B ⊆ basisChartTarget e a) (f : M → ℝ) (hf : Continuous f) :
    (∫ p in basisInverseChart e a '' B, f p ∂normalizedChartVolume g e) =
      (((selectedChartVolume g e) univ)⁻¹).toReal *
        ∫ z, f (basisInverseChart e a z)
          ∂(volume.restrict B).withDensity (fun z => ENNReal.ofReal (basisDensity g e a z)) := by
  rw [normalizedVolume_restrict_basis_box g e a B hB hBT, integral_smul_measure,
    integral_map (inverse_weighted_aemeasurable g e a B hB.measurableSet hBT) hf.aestronglyMeasurable]
  rfl

omit [T2Space M] [CompactSpace M] in
private theorem twoCopies_map_integral {X : Type*} [MeasurableSpace X]
    (weightedMeasure : Measure X) [SFinite weightedMeasure] (F : X → M) (hF : AEMeasurable F weightedMeasure)
    (f : M → ℝ) (hf : Continuous f) :
    (∫ p : M × M, (f p.2 - f p.1) ^ 2 ∂(Measure.map F weightedMeasure).prod (Measure.map F weightedMeasure)) =
      ∫ z : X × X, (f (F z.2) - f (F z.1)) ^ 2 ∂weightedMeasure.prod weightedMeasure := by
  let A := hF.mk F
  have hA : Measurable A := hF.measurable_mk
  have hm : Measure.map F weightedMeasure = Measure.map A weightedMeasure := Measure.map_congr hF.ae_eq_mk
  have hprod : (Measure.map F weightedMeasure).prod (Measure.map F weightedMeasure) =
      Measure.map (Prod.map A A) (weightedMeasure.prod weightedMeasure) := by
    rw [hm]
    exact Measure.map_prod_map weightedMeasure weightedMeasure hA hA
  have hφ : Measurable (fun p : M × M => (f p.2 - f p.1) ^ 2) :=
    ((hf.measurable.comp measurable_snd).sub (hf.measurable.comp measurable_fst)).pow_const 2
  rw [hprod, integral_map (hA.prodMap hA).aemeasurable hφ.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := weightedMeasure) (ν := weightedMeasure)).ae hF.ae_eq_mk,
    (Measure.quasiMeasurePreserving_snd (μ := weightedMeasure) (ν := weightedMeasure)).ae hF.ae_eq_mk] with z hz₁ hz₂
  change (f (A z.2) - f (A z.1)) ^ 2 = (f (F z.2) - f (F z.1)) ^ 2
  rw [hz₁, hz₂]

/-- The actual normalized local two-copy integral is the actual weighted
coordinate two-copy integral times the SQUARE of the literal normalization. -/
theorem normalizedVolume_restrict_basis_box_twoCopies
    (e : Module.Basis (Fin n) ℝ E) (a : M) (B : Set (Fin n → ℝ))
    (hB : IsCompact B) (hBT : B ⊆ basisChartTarget e a) (f : M → ℝ) (hf : Continuous f) :
    (∫ p : M × M, (f p.2 - f p.1) ^ 2
      ∂((normalizedChartVolume g e).restrict (basisInverseChart e a '' B)).prod
        ((normalizedChartVolume g e).restrict (basisInverseChart e a '' B))) =
      ((((selectedChartVolume g e) univ)⁻¹).toReal) ^ 2 *
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          (f (basisInverseChart e a z.2) - f (basisInverseChart e a z.1)) ^ 2
          ∂((volume.restrict B).withDensity (fun z => ENNReal.ofReal (basisDensity g e a z))).prod
            ((volume.restrict B).withDensity (fun z => ENNReal.ofReal (basisDensity g e a z))) := by
  rw [normalizedVolume_restrict_basis_box g e a B hB hBT,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, integral_smul_measure,
    ENNReal.toReal_mul, smul_eq_mul,
    twoCopies_map_integral _ _ (inverse_weighted_aemeasurable g e a B hB.measurableSet hBT) f hf]
  ring

/-- Actual global metric gradient energy; no completion or operator profile. -/
def gradientEnergy (f : M → ℝ) (p : M) : ℝ :=
  g.inner p (globalGradient g f p) (globalGradient g f p)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] in
private theorem gradientEnergy_nonneg (f : M → ℝ) (p : M) : 0 ≤ gradientEnergy g f p := by
  by_cases h : globalGradient g f p = 0
  · simp only [gradientEnergy, h, map_zero]
    exact le_rfl
  · exact (g.pos p _ h).le

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] in
private theorem gradientEnergy_continuous (f : M → ℝ)
    (hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f) : Continuous (gradientEnergy g f) := by
  let U : NumStability.Analysis.Geometry.SmoothTangentField (𝓘(ℝ, E)) M :=
    ⟨globalGradient g f, globalGradient_contMDiff g f hf⟩
  exact (metricPairing_contMDiff g U U).continuous

variable [Nonempty M]

/-- The actual metric and canonical normalized volume give ONE fixed compact
neighborhood per point, positive actual mass, and an oscillation constant
independent of EVERY smooth scalar. All integrability is derived. This is a
local estimate for the completed-kernel proof, not a supplied kernel law. -/
theorem exists_local_twoCopy_gradient_bound (e : Module.Basis (Fin n) ℝ E) (a : M) :
    ∃ K : Set M, IsCompact K ∧ MeasurableSet K ∧ K ⊆ (chartAt E a).source ∧
      a ∈ interior K ∧ 0 < normalizedChartVolume g e K ∧
      ∃ A ≥ (0 : ℝ), ∀ (f : M → ℝ) (_hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ f),
        Integrable (gradientEnergy g f) (normalizedChartVolume g e) ∧
        Integrable (fun z : M × M => (f z.2 - f z.1) ^ 2)
          (((normalizedChartVolume g e).restrict K).prod ((normalizedChartVolume g e).restrict K)) ∧
        (∫ z : M × M, (f z.2 - f z.1) ^ 2
          ∂((normalizedChartVolume g e).restrict K).prod ((normalizedChartVolume g e).restrict K)) ≤
          A * ∫ p, gradientEnergy g f p ∂normalizedChartVolume g e := by
  let z₀ := e.equivFunL ((chartAt E a) a)
  have hz₀ : z₀ ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) a)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source (mem_chart_source E a)
  obtain ⟨r, hr, C, hC, m, hm, D, hD, hT, hρbounds, hboxbound⟩ :=
    exists_chart_box_oscillation_bound g e a z₀ hz₀
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  let l : Fin n → ℝ := fun i => z₀ i - ε
  let u : Fin n → ℝ := fun i => z₀ i + ε
  let B := coordinateBox l u
  have hlu : ∀ i, l i ≤ u i := fun _ => by dsimp only [l, u]; linarith
  have hsmall : B ⊆ Metric.closedBall z₀ r := by
    intro z hz
    have hnorm : ‖z - z₀‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).mpr fun i => by
      have hi := hz i (mem_univ i)
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> dsimp only [l, u] at hi <;> linarith [hi.1, hi.2]
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hnorm.trans (by dsimp only [ε]; linarith)
  have hwide : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ (3 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hBT : B ⊆ basisChartTarget e a := hsmall.trans (hwide.trans hT)
  have hB : IsCompact B := by
    have he : B = {z | ∀ i, z i ∈ Icc (l i) (u i)} := by
      ext z
      change (∀ i ∈ (univ : Set (Fin n)), z i ∈ Icc (l i) (u i)) ↔
        ∀ i, z i ∈ Icc (l i) (u i)
      simp only [mem_univ, forall_const]
    rw [he]
    exact isCompact_pi_infinite fun _ => isCompact_Icc
  let K := basisInverseChart e a '' B
  have hK : IsCompact K := hB.image_of_continuousOn ((inverse_continuousOn e a).mono hBT)
  have hKS : K ⊆ (chartAt E a).source := by
    rintro p ⟨z, hz, rfl⟩
    exact (chartAt E a).map_target (hBT hz)
  let O : Set (Fin n → ℝ) := Set.univ.pi fun i => Ioo (l i) (u i)
  let U := (chartAt E a).source ∩ (chartAt E a) ⁻¹' (e.equivFunL ⁻¹' O)
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hU : IsOpen U := (chartAt E a).isOpen_inter_preimage (hO.preimage e.equivFunL.continuous)
  have haU : a ∈ U := by
    refine ⟨mem_chart_source E a, fun i _ => ?_⟩
    change z₀ i ∈ Ioo (z₀ i - ε) (z₀ i + ε)
    constructor <;> linarith
  have hUK : U ⊆ K := by
    intro p hp
    let z := e.equivFunL ((chartAt E a) p)
    refine ⟨z, fun i _ => ⟨(hp.2 i (mem_univ i)).1.le, (hp.2 i (mem_univ i)).2.le⟩, ?_⟩
    simp only [basisInverseChart, Function.comp_apply, z,
      e.equivFunL.symm_apply_apply, (chartAt E a).left_inv hp.1]
  let μ := normalizedChartVolume g e
  let ν : Measure (Fin n → ℝ) := volume.restrict B
  let ρ := basisDensity g e a
  let weightedMeasure := ν.withDensity (fun z => ENNReal.ofReal (ρ z))
  let s := ((selectedChartVolume g e) univ)⁻¹
  let q := s.toReal
  have hs0 : s ≠ 0 := ENNReal.inv_ne_zero.mpr
    (chartVolume_finite g e (selectedChartCover (E := E) (M := M))).ne
  have hsTop : s ≠ (⊤ : ℝ≥0∞) := ENNReal.inv_ne_top.mpr
    (chartVolume_pos g e (selectedChartCover (E := E) (M := M))).ne'
  have hq : 0 < q := ENNReal.toReal_pos hs0 hsTop
  let L := (n : ℝ) * ν.real univ * ((∑ i, (u i - l i) ^ 2) * C)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hC.le)
  let A := q * D ^ 2 * L / m
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (mul_nonneg hq.le (sq_nonneg D)) hL) hm.le
  refine ⟨K, hK, hK.measurableSet, hKS,
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds haU) hUK),
    (normalizedVolume_pos_open g e U hU ⟨a, haU⟩).trans_le (measure_mono hUK), A, hA, ?_⟩
  intro f hf
  let : IsProbabilityMeasure μ := normalizedChartVolume_probability g e
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hB.measure_ne_top
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hEg : Continuous (gradientEnergy g f) := gradientEnergy_continuous g f hf
  have hiGlobal : Integrable (gradientEnergy g f) μ :=
    hEg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ : Continuous (fun p : M × M => (f p.2 - f p.1) ^ 2) :=
    ((hf.continuous.comp continuous_snd).sub (hf.continuous.comp continuous_fst)).pow 2
  have hiφ : Integrable (fun p : M × M => (f p.2 - f p.1) ^ 2)
      ((μ.restrict K).prod (μ.restrict K)) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hiGlobal, hiφ, ?_⟩
  let E₀ := coordinateEnergy g e a f
  let H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun z => (f (basisInverseChart e a z.2) - f (basisInverseChart e a z.1)) ^ 2
  have hmem : ∀ᵐ z ∂ν, z ∈ B := ae_restrict_mem hB.measurableSet
  have hρlow : ∀ᵐ z ∂ν, m ≤ ρ z :=
    hmem.mono fun z hz => (hρbounds z (hwide (hsmall hz))).1
  have hρhigh : ∀ᵐ z ∂ν, ρ z ≤ D :=
    hmem.mono fun z hz => (hρbounds z (hwide (hsmall hz))).2
  have hρ : AEMeasurable ρ ν :=
    ((density_continuousOn g e a).mono hBT).aemeasurable hB.measurableSet
  have hEc : ContinuousOn E₀ B :=
    hEg.comp_continuousOn ((inverse_continuousOn e a).mono hBT)
  have hiE : Integrable E₀ ν := hEc.integrableOn_compact hB
  have hFc : ContinuousOn (fun z => f (basisInverseChart e a z)) B :=
    hf.continuous.comp_continuousOn ((inverse_continuousOn e a).mono hBT)
  have hHc : ContinuousOn H (B ×ˢ B) :=
    ((hFc.comp (continuous_snd.continuousOn (s := B ×ˢ B)) (fun _ hz => hz.2)).sub
      (hFc.comp (continuous_fst.continuousOn (s := B ×ˢ B)) (fun _ hz => hz.1))).pow 2
  have hiH : Integrable H (ν.prod ν) := by
    rw [show ν = volume.restrict B from rfl, Measure.prod_restrict]
    exact hHc.integrableOn_compact (hB.prod hB)
  have hweighted := integral_twoCopies_le ν ρ hρ D hD.le hρhigh H hiH (fun _ => sq_nonneg _)
  have hlower := integral_energy_lower ν ρ m D hm.le hD.le hρlow hρhigh E₀ hiE
    (fun z => gradientEnergy_nonneg g f (basisInverseChart e a z))
  have hEν : (∫ z, E₀ z ∂ν) ≤ (∫ z, E₀ z ∂weightedMeasure) / m :=
    (le_div_iff₀ hm).mpr (by nlinarith only [hlower])
  have hraw : (∫ z, H z ∂ν.prod ν) ≤ L * ∫ z, E₀ z ∂ν := by
    have h := hboxbound f hf l u hlu hsmall
    simp_rw [boxMeasure_eq_restrict l u] at h
    have heq : (n : ℝ) * ν.real univ *
        (∑ i, (u i - l i) ^ 2 * (C * ∫ z, E₀ z ∂ν)) = L * ∫ z, E₀ z ∂ν := by
      rw [← Finset.sum_mul]
      dsimp only [L]
      ring
    exact h.trans_eq heq
  have hlocalEnergy : (∫ p, gradientEnergy g f p ∂μ.restrict K) = q * ∫ z, E₀ z ∂weightedMeasure :=
    normalizedVolume_restrict_basis_box_integral g e a B hB hBT (gradientEnergy g f) hEg
  have hlocalLE : q * ∫ z, E₀ z ∂weightedMeasure ≤ ∫ p, gradientEnergy g f p ∂μ := by
    rw [← hlocalEnergy]
    exact setIntegral_le_integral hiGlobal (Eventually.of_forall fun p => gradientEnergy_nonneg g f p)
  have hscaled : (∫ p : M × M, (f p.2 - f p.1) ^ 2 ∂(μ.restrict K).prod (μ.restrict K)) =
      q ^ 2 * ∫ z, H z ∂weightedMeasure.prod weightedMeasure :=
    normalizedVolume_restrict_basis_box_twoCopies g e a B hB hBT f hf.continuous
  calc
    _ = q ^ 2 * ∫ z, H z ∂weightedMeasure.prod weightedMeasure := hscaled
    _ ≤ q ^ 2 * (D ^ 2 * ∫ z, H z ∂ν.prod ν) :=
      mul_le_mul_of_nonneg_left hweighted (sq_nonneg q)
    _ ≤ q ^ 2 * (D ^ 2 * (L * ∫ z, E₀ z ∂ν)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hraw (sq_nonneg D)) (sq_nonneg q)
    _ ≤ q ^ 2 * (D ^ 2 * (L * ((∫ z, E₀ z ∂weightedMeasure) / m))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEν hL) (sq_nonneg D)) (sq_nonneg q)
    _ = A * (q * ∫ z, E₀ z ∂weightedMeasure) := by dsimp only [A]; ring
    _ ≤ A * ∫ p, gradientEnergy g f p ∂μ := mul_le_mul_of_nonneg_left hlocalLE hA

end NumStability.Geometry.Manifold.RiemannianLocalTwoCopyGradient
