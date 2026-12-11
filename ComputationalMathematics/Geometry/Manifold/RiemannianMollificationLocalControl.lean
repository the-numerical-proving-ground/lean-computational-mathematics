import ComputationalMathematics.Analysis.PartialDifferentialEquations.HaarMollificationLocalControl
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyCoordinateWeakGradient
import Mathlib.Topology.Separation.Regular

/-!
# Local interval and chart-support control of actual energy readout mollification

Positive compact chart-density transport moves bounds on the same energy
inclusion to its canonical Haar-L2 value readout. Actual kernel support shrinks
uniformly on each compact region, giving simultaneous interval preservation
and genuine chart support. Every readout component has the support conclusion.
Original norms and all finite dimensions, including zero, are retained.
Global graph-core gluing and nonlinear/Fisher closure remain later steps.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianMollificationLocalControl

open Bundle
open RiemannianEnergyCoordinateWeakGradient RiemannianEnergyHilbert
open RiemannianVolumeGluing BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.PartialDifferentialEquations
open DivergenceMollifierCommutator HaarMollificationL2 HaarMollificationLocalControl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual completed-energy readout, in every coordinate component, has
its true mollified support eventually inside any chosen open neighborhood
of the actual compact cutoff support. No support callback is a premise. -/
theorem eventually_readout_mollification_supported
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (i : Option (Fin n)) (U : energyHilbert g e)
    (κ : (Fin n → ℝ) → ℝ) (hcκ : HasCompactSupport κ)
    (O : Set (Fin n → ℝ)) (hO : IsOpen O) (hχO : tsupport χ ⊆ O) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let w := readout g e a χ hχ hcχ hsχ i U
    ∀ᶠ k : ℕ in atTop, tsupport (mollify μ (kernel κ k) w) ⊆ O := by
  exact eventually_mollify_tsupport_subset (Pi.basisFun ℝ (Fin n)).addHaar κ hcκ
    (readout g e a χ hχ hcχ hsχ i U) (tsupport χ) O hcχ hO hχO
      (readout_zero_off_support g e a χ hχ hcχ hsχ i U)

/-- Bounds on the SAME actual energy inclusion transfer to its true Haar-L2
readout and then to every late smooth convolution at every point of K.
Compact positive-density measure transport is proved by the canonical parent;
no arbitrary total inverse-chart pushforward or chosen smooth representative
is assumed. The cutoff equals one on actual neighborhoods of K. -/
theorem eventually_readout_mollification_mem_Icc
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (U : energyHilbert g e) (A B : ℝ)
    (hbound : ∀ᵐ p ∂normalizedChartVolume g e, energyInclusion g e U p ∈ Icc A B)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hone : ∀ q ∈ K, χ =ᶠ[𝓝 q] 1)
    (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ1 : (∫ y, κ y ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let w := readout g e a χ hχ hcχ hsχ none U
    ∀ᶠ k : ℕ in atTop, ∀ q ∈ K, mollify μ (kernel κ k) w q ∈ Icc A B := by
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  let w := readout g e a χ hχ hcχ hsχ none U
  let O := basisChartTarget e a ∩ interior {q : Fin n → ℝ | χ q = 1}
  have hO : IsOpen O := (basisChartTarget_isOpen e a).inter isOpen_interior
  have hKO : K ⊆ O := by
    intro q hq
    have hχq : χ q = 1 := (hone q hq).eq_of_nhds
    refine ⟨hsχ (subset_tsupport χ (by change χ q ≠ 0; rw [hχq]; exact one_ne_zero)), ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (hone q hq)
  obtain ⟨V, hV, hKV, hVO, hcV⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  have hVS : closure V ⊆ basisChartTarget e a := fun q hq => (hVO hq).1
  have hχone : ∀ q ∈ V, χ q = 1 := by
    intro q hq
    have hmem : q ∈ {y : Fin n → ℝ | χ y = 1} :=
      interior_subset ((hVO (subset_closure hq)).2)
    exact hmem
  have hraw : ∀ᵐ q ∂μ.restrict (closure V),
      energyInclusion g e U (basisInverseChart e a q) ∈ Icc A B :=
    ae_inverse_on_compact g e a (closure V) hcV hVS hbound
  have hraw' : ∀ᵐ q ∂μ, q ∈ closure V →
      energyInclusion g e U (basisInverseChart e a q) ∈ Icc A B :=
    (ae_restrict_iff' isClosed_closure.measurableSet).mp hraw
  have hw : (w : (Fin n → ℝ) → ℝ) =ᵐ[μ]
      fun q => χ q * energyInclusion g e U (basisInverseChart e a q) :=
    value_readout_ae g e a χ hχ hcχ hsχ U
  have hwbound : ∀ᵐ q ∂μ.restrict V, w q ∈ Icc A B := by
    apply (ae_restrict_iff' hV.measurableSet).mpr
    filter_upwards [hw, hraw'] with q hwq hrawq
    intro hq
    rw [hwq, hχone q hq, one_mul]
    exact hrawq (subset_closure hq)
  exact eventually_mollify_mem_Icc_on_compact μ κ hκ hcκ hκ0 hκ1 w A B K V hK hV hKV hwbound

/-- The SAME actual chosen sequence simultaneously has genuine chart support
and preserves the original interval on every compact region where the cutoff
is one as a neighborhood germ. This is the local control needed for gluing;
global graph-core approximation is not asserted. -/
theorem eventually_readout_mollification_control
    (a : M) (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ basisChartTarget e a)
    (U : energyHilbert g e) (A B : ℝ)
    (hbound : ∀ᵐ p ∂normalizedChartVolume g e, energyInclusion g e U p ∈ Icc A B)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (hone : ∀ q ∈ K, χ =ᶠ[𝓝 q] 1)
    (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ1 : (∫ y, κ y ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1) :
    let μ := (Pi.basisFun ℝ (Fin n)).addHaar
    let w := readout g e a χ hχ hcχ hsχ none U
    ∀ᶠ k : ℕ in atTop,
      tsupport (mollify μ (kernel κ k) w) ⊆ basisChartTarget e a ∧
        ∀ q ∈ K, mollify μ (kernel κ k) w q ∈ Icc A B := by
  filter_upwards [eventually_readout_mollification_supported g e a χ hχ hcχ hsχ none U
      κ hcκ (basisChartTarget e a) (basisChartTarget_isOpen e a) hsχ,
    eventually_readout_mollification_mem_Icc g e a χ hχ hcχ hsχ U A B hbound K hK hone
      κ hκ hcκ hκ0 hκ1] with k hs hb
  exact ⟨hs, hb⟩


end NumStability.Geometry.Manifold.RiemannianMollificationLocalControl
