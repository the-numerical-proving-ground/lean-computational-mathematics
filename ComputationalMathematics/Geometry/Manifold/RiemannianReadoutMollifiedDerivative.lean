import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyDivergenceMollification

/-!
# Actual derivatives of the canonical energy readout mollifications

The actual completed-energy weak derivative identities discharge every weak
premise of convolution differentiation. Genuine Haar-L2 mollification then
gives strong convergence of these actual derivative classes. The actual
compact chart cutoff CLM transfers them to normalized manifold L2.
No caller weak derivative, H1/H2, derivative-convergence or norm profile is
assumed. Original norms, all finite dimensions including zero, and compact
disconnected/nonorientable geometry remain. Global graph convergence is later.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianReadoutMollifiedDerivative

open RiemannianEnergyCoordinateWeakGradient RiemannianEnergyHilbert
open RiemannianVolumeGluing RiemannianChartL2Localization
open BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.PartialDifferentialEquations
open DivergenceMollifierCommutator HaarMollificationL2 FriedrichsKernelDilation
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Actual convolution differentiation for the canonical readouts. The weak
derivative premise is derived from the actual energy completion, not supplied. -/
theorem readout_mollified_fderiv_eq
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (U : energyHilbert g e) (ρ : (Fin n → ℝ) → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) (j : Fin n) (x : Fin n → ℝ) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let W := readout g e a χ hχ hcχ hsχ none U
    let V := readout g e a χ hχ hcχ hsχ (some j) U
    fderiv ℝ (mollify μ ρ W) x (Pi.single j 1) = mollify μ ρ V x := by
  apply mollified_fderiv_eq_of_weak (Pi.basisFun ℝ (Fin n)).addHaar ρ hρ hcρ
    (readout g e a χ hχ hcχ hsχ none U) (readout g e a χ hχ hcχ hsχ (some j) U)
    (Pi.single j 1) _ x
  intro ψ hψ hcψ
  exact readout_weak_derivative g e a χ hχ hcχ hsχ j U ψ hψ hcψ

/-- Actual original-Haar-L2 classes of the derivatives of the SAME literal
smooth convolutions, with strong convergence to canonical energy derivatives. -/
theorem readout_mollified_derivative_sequence
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (U : energyHilbert g e) (κ : (Fin n → ℝ) → ℝ)
    (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ1 : (∫ y, κ y ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let W := readout g e a χ hχ hcχ hsχ none U
    let V := fun j => readout g e a χ hχ hcχ hsχ (some j) U
    ∃ D : Fin n → ℕ → Lp ℝ 2 μ,
      (∀ j k, (D j k : (Fin n → ℝ) → ℝ) =ᵐ[μ]
        fun x => fderiv ℝ (mollify μ (kernel κ k) W) x (Pi.single j 1)) ∧
      ∀ j, Tendsto (D j) atTop (𝓝 (V j)) := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let W := readout g e a χ hχ hcχ hsχ none U
  let V := fun j => readout g e a χ hχ hcχ hsχ (some j) U
  refine ⟨fun j k => mollifier μ κ hκ hcκ hκ0 hκ1 k (V j), ?_, ?_⟩
  · intro j k
    have hj := mollifier_ae μ κ hκ hcκ hκ0 hκ1 k (V j)
    exact hj.trans (Eventually.of_forall (fun x =>
      (readout_mollified_fderiv_eq g e a χ hχ hcχ hsχ U (kernel κ k)
        (scaledKernel_contDiff κ hκ (scale k))
        (scaledKernel_hasCompactSupport κ hcκ (scale_pos k)) j x).symm))
  · intro j
    exact mollifier_tendsto μ κ hκ hcκ hκ0 hκ1 (V j)

/-- Actual compact coefficient weighting and chart transport preserve the
same derivative limit in normalized manifold L2. The weight is ordinary
continuous compact scalar data; its operator bound is derived by the existing
actual chart-density CLM. No caller norm or convergence profile is assumed. -/
theorem weighted_readout_mollified_derivative_sequence
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (U : energyHilbert g e) (τ : (Fin n → ℝ) → ℝ)
    (hτ : Continuous τ) (hcτ : HasCompactSupport τ) (hsτ : tsupport τ ⊆ basisChartTarget e a)
    (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ1 : (∫ y, κ y ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let ν := normalizedChartVolume g e
    let W := readout g e a χ hχ hcχ hsχ none U
    let V := fun j => readout g e a χ hχ hcχ hsχ (some j) U
    ∃ Z : Fin n → ℕ → Lp ℝ 2 ν,
      (∀ j k, (Z j k : M → ℝ) =ᵐ[ν] supportedPullback e a
        (fun q => τ q * fderiv ℝ (mollify μ (kernel κ k) W) q (Pi.single j 1))) ∧
      ∀ j, Tendsto (Z j) atTop (𝓝 (cutoffL2CLM g e a τ hτ hcτ hsτ (V j))) := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let ν := normalizedChartVolume g e
  let W := readout g e a χ hχ hcχ hsχ none U
  let V := fun j => readout g e a χ hχ hcχ hsχ (some j) U
  let L := cutoffL2CLM g e a τ hτ hcτ hsτ
  let J := mollifier μ κ hκ hcκ hκ0 hκ1
  have hAC : metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) ≪ μ :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  refine ⟨fun j k => L (J k (V j)), ?_, ?_⟩
  · intro j k
    have hh := hAC.ae_le (mollifier_ae μ κ hκ hcκ hκ0 hκ1 k (V j))
    have he : (fun q => τ q * J k (V j) q) =ᵐ[
        metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)]
        fun q => τ q * fderiv ℝ (mollify μ (kernel κ k) W) q (Pi.single j 1) := by
      filter_upwards [hh] with q hq
      have hd := readout_mollified_fderiv_eq g e a χ hχ hcχ hsχ U (kernel κ k)
        (scaledKernel_contDiff κ hκ (scale k))
        (scaledKernel_hasCompactSupport κ hcκ (scale_pos k)) j q
      change τ q * J k (V j) q = _
      rw [hq]
      exact congrArg (fun t : ℝ => τ q * t) hd.symm
    exact (cutoffL2_ae g e a τ hτ hcτ hsτ (J k (V j))).trans
      (supportedPullback_congr_of_coordinate_ae g e a he)
  · intro j
    exact L.continuous.continuousAt.tendsto.comp (mollifier_tendsto μ κ hκ hcκ hκ0 hκ1 (V j))


end NumStability.Geometry.Manifold.RiemannianReadoutMollifiedDerivative
