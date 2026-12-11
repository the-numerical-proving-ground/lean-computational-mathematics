import ComputationalMathematics.Geometry.Manifold.FiniteBasisChartMeasure
import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeMass
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Normalized Riemannian volume in basis charts

The standard finite-coordinate Haar measure agrees with coordinate volume.
Actual metric densities and finite positive total volume give the normalized
chart pushforward and supported integral identities. Normalization preserves
positive measure on every nonempty open set.

An inverse-basis operator bound constructs a positive coordinate box in a
prescribed model-space ball. Its chart image is a compact measurable set
containing a neighborhood of the chart center and has positive normalized
volume. These constructions include zero-dimensional coordinate spaces.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators
namespace NumStability.Geometry.Manifold.RiemannianNormalizedChartTransport

open RiemannianVolumeGluing RiemannianVolumeMass FiniteBasisChartMeasure
open BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

/-- The standard coordinate basis Haar measure is the ORIGINAL Pi Lebesgue
measure, without any Euclidean renorming or determinant assumption. -/
theorem standardBasis_addHaar_eq_volume :
    (Pi.basisFun ℝ (Fin n)).addHaar = (volume : Measure (Fin n → ℝ)) := by
  rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
    MeasureTheory.addHaarMeasure_eq_volume_pi]

/-- The actual standard-coordinate metric measure is literally restricted
Pi Lebesgue measure weighted by the actual unoriented sqrt-det density. -/
theorem metricCoordinateMeasure_eq_volumeDensity
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n → ℝ)) :
    metricCoordinateMeasure G S = (volume.restrict S).withDensity
      (fun z => ENNReal.ofReal (Real.sqrt (G z).det)) := by
  unfold metricCoordinateMeasure
  unfold NumStability.Analysis.Geometry.OpenCoordinateWeightedIBP.localCoordinateMeasure
  rw [standardBasis_addHaar_eq_volume]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical normalized measure has the actual inverse-chart pushforward
on EVERY chart. The inverse mass is the literal actual raw total volume. -/
theorem normalizedVolume_restrict_chart_eq_basisMap
    (e : Module.Basis (Fin n) ℝ E) (a : M) :
    (normalizedChartVolume g e).restrict (chartAt E a).source =
      ((selectedChartVolume g e) univ)⁻¹ • Measure.map (basisInverseChart e a)
        (metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)) := by
  have hAE : ∀ᵐ p ∂localChartMeasure g e a, p ∈ (chartAt E a).source := by
    rw [ae_iff]
    exact localChartMeasure_compl_source g e a
  have hs : (localChartMeasure g e a).restrict (chartAt E a).source = localChartMeasure g e a :=
    Measure.restrict_eq_self_of_ae_mem hAE
  rw [normalizedChartVolume, Measure.restrict_smul]
  change ((selectedChartVolume g e) univ)⁻¹ •
      (chartVolume g e (selectedChartCover (E := E) (M := M))).restrict (chartAt E a).source = _
  rw [chartVolume_restrict_chart, hs, localChartMeasure_eq_basisMap]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual continuous chart-supported scalar has the genuine normalized
coordinate integral, with literal real coefficient 1/(actual total volume). -/
theorem integral_normalizedVolume_of_tsupport_subset_basis
    (e : Module.Basis (Fin n) ℝ E) (a : M) (f : M → ℝ) (hf : Continuous f)
    (hs : tsupport f ⊆ (chartAt E a).source) :
    (∫ p, f p ∂normalizedChartVolume g e) =
      ((selectedChartVolume g e).real univ)⁻¹ *
        ∫ z, f (basisInverseChart e a z)
          ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) := by
  rw [normalizedChartVolume, integral_smul_measure]
  rw [show (∫ p, f p ∂selectedChartVolume g e) =
      ∫ z, f (basisInverseChart e a z)
        ∂metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) from
    integral_chartVolume_of_tsupport_subset_basis g e
      (selectedChartCover (E := E) (M := M)) a f hf hs]
  simp only [ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

/-- Actual finite raw mass makes normalization preserve positivity on EVERY
nonempty open set. No probability or full-support profile is assumed. -/
theorem normalizedVolume_pos_open (e : Module.Basis (Fin n) ℝ E)
    (U : Set M) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < normalizedChartVolume g e U := by
  let C := selectedChartCover (E := E) (M := M)
  have hfinite : selectedChartVolume g e univ ≠ (⊤ : ℝ≥0∞) := (chartVolume_finite g e C).ne
  have hraw : 0 < selectedChartVolume g e U := chartVolume_pos_open g e C U hU hne
  rw [normalizedChartVolume, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfinite) hraw.ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The original inverse-basis operator bound places a strictly positive
coordinate box inside ANY original-E ball. Empty coordinates are included. -/
theorem exists_positive_box_in_basis_ball (e : Module.Basis (Fin n) ℝ E)
    (z₀ : Fin n → ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ ε > (0 : ℝ), ∀ z ∈ Set.univ.pi (fun i => Icc (z₀ i - ε) (z₀ i + ε)),
      e.equivFunL.symm z ∈ Metric.ball (e.equivFunL.symm z₀) R := by
  let K := ‖e.equivFunL.symm.toContinuousLinearMap‖ + 1
  have hK : 0 < K := by dsimp only [K]; linarith [norm_nonneg e.equivFunL.symm.toContinuousLinearMap]
  let ε := R / (2 * K)
  have hε : 0 < ε := div_pos hR (mul_pos (by norm_num) hK)
  have hprod : K * ε = R / 2 := by dsimp only [ε]; field_simp [ne_of_gt hK]
  refine ⟨ε, hε, fun z hz => ?_⟩
  have hzcoord (i : Fin n) : |z i - z₀ i| ≤ ε := by
    have hi := hz i (mem_univ i)
    rw [abs_le]
    constructor <;> linarith [hi.1, hi.2]
  have hnorm : ‖z - z₀‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).mpr fun i => by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hzcoord i
  have hlin := e.equivFunL.symm.toContinuousLinearMap.le_opNorm_of_le hnorm
  have hop : ‖e.equivFunL.symm.toContinuousLinearMap‖ ≤ K := by dsimp only [K]; linarith
  have hbound : ‖e.equivFunL.symm (z - z₀)‖ < R :=
    (hlin.trans (mul_le_mul_of_nonneg_right hop hε.le)).trans_lt (by rw [hprod]; linarith)
  simpa only [Metric.mem_ball, dist_eq_norm, ← map_sub] using hbound

set_option backward.isDefEq.respectTransparency false in
/-- A genuine compact chart box contains a genuine open neighborhood of the
chart center and therefore has strictly positive canonical normalized mass.
Measurability is derived from actual compactness, not supplied as a law. -/
theorem exists_compact_positive_chart_box [T2Space M]
    (e : Module.Basis (Fin n) ℝ E) (a : M) :
    ∃ ε > (0 : ℝ), ∃ K : Set M,
      K = basisInverseChart e a '' (Set.univ.pi fun i =>
        Icc (e.equivFunL ((chartAt E a) a) i - ε) (e.equivFunL ((chartAt E a) a) i + ε)) ∧
      IsCompact K ∧ MeasurableSet K ∧
      K ⊆ (chartAt E a).source ∧ a ∈ interior K ∧
        0 < normalizedChartVolume g e K := by
  let z₀ := e.equivFunL ((chartAt E a) a)
  have htarget : (chartAt E a).target ∈ 𝓝 ((chartAt E a) a) :=
    (chartAt E a).open_target.mem_nhds ((chartAt E a).map_source (mem_chart_source E a))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp htarget
  obtain ⟨ε, hε, hball⟩ := exists_positive_box_in_basis_ball e z₀ R hR
  let B : Set (Fin n → ℝ) := Set.univ.pi fun i => Icc (z₀ i - ε) (z₀ i + ε)
  let O : Set (Fin n → ℝ) := Set.univ.pi fun i => Ioo (z₀ i - ε) (z₀ i + ε)
  have hB : IsCompact B := by
    have he : B = {z | ∀ i, z i ∈ Icc (z₀ i - ε) (z₀ i + ε)} := by
      ext z
      simp only [B, Set.mem_pi, mem_univ, forall_const, mem_ofPred_eq]
    rw [he]
    exact isCompact_pi_infinite fun _ => isCompact_Icc
  have hBT : B ⊆ basisChartTarget e a := fun z hz => by
    apply hsub
    simpa only [z₀, e.equivFunL.symm_apply_apply] using hball z hz
  have hInv : ContinuousOn (basisInverseChart e a) B :=
    (chartAt E a).symm.continuousOn.comp e.equivFunL.symm.continuous.continuousOn hBT
  let K := basisInverseChart e a '' B
  have hK : IsCompact K := hB.image_of_continuousOn hInv
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  let U := (chartAt E a).source ∩ (chartAt E a) ⁻¹' (e.equivFunL ⁻¹' O)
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
  have hKsource : K ⊆ (chartAt E a).source := by
    rintro p ⟨z, hz, rfl⟩
    exact (chartAt E a).map_target (hBT hz)
  exact ⟨ε, hε, K, rfl, hK, hK.measurableSet, hKsource,
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds haU) hUK),
    (normalizedVolume_pos_open g e U hU ⟨a, haU⟩).trans_le (measure_mono hUK)⟩

end NumStability.Geometry.Manifold.RiemannianNormalizedChartTransport
