import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradientLocalConstants
import ComputationalMathematics.Geometry.Manifold.RiemannianAnnihilatorEnergyLift
import ComputationalMathematics.Geometry.Manifold.RiemannianChartL2Localization
import ComputationalMathematics.Analysis.Geometry.EuclideanWeightedDivergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Sequences

/-!
# Energy-coordinate readouts on the original Haar L2 space

For an actual smooth compact coordinate cutoff supported INSIDE an actual
basis-chart target, the literal localized coordinate function and each of its
ordinary coordinate derivatives have one Haar-L2 bound by the EXISTING smooth
energy norm. Positive actual chart density, actual metric-frame duality, and
compactness derive that bound before the smooth scalar is chosen. Extension
along the actual dense smooth energy map then constructs genuine continuous
linear readouts on the EXISTING energy completion. Compact-test integration
by parts passes through that completion, in the ORIGINAL Haar/Pi/Lp norms.

The value readout is identified with cutoff times the SAME actual energy
inclusion, by actual measure transport and AE subsequences. No weak-gradient,
H1, coordinate-norm comparison, representative, or regularity profile is a
premise. No norm or scalar instance is installed on an old carrier. Coordinate
dimension zero is retained; its directional family is simply empty. This does
not prove graph-core bounded approximation, a commutator limit, Fisher
differentiation, LSI, or heat spatial smoothness.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianEnergyCoordinateWeakGradient

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianLaplacianL2 RiemannianSmoothFieldHilbert
open RiemannianCompletedGradient RiemannianAnnihilatorEnergyLift
open RiemannianChartBoxComparison RiemannianLocalTwoCopyGradient
open RiemannianNormalizedChartTransport RiemannianChartL2Localization
open BasisChartCoordinates BasisChartDifferentialTransport MetricChartDensity
open FiniteModelRiemannianGradient FiniteBoxGradientEstimate
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open NumStability.MeasureTheory.LocalL2Oscillation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [nonemptyM : Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

/-- The real `L²` space on `Fin n → ℝ` for the Haar measure normalized on the standard basis,
that is, Lebesgue measure. -/
abbrev HaarL2 (n : ℕ) := Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem inverse_continuousOn (a : M) :
    ContinuousOn (basisInverseChart e a) (basisChartTarget e a) :=
  (chartAt E a).symm.continuousOn.comp e.equivFunL.symm.continuous.continuousOn
    (fun _ hz => hz)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem coordinate_contDiffOn (a : M)
    (f : scalarAlgebra (E := E) (M := M)) :
    ContDiffOn ℝ ∞ (basisCoordinateFunction e a (f : M → ℝ)) (basisChartTarget e a) := by
  have he : ContMDiffOn (𝓘(ℝ, Fin n → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm
      (basisChartTarget e a) := e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  have hi := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := a)).comp he
    (fun _ hz => hz)
  exact (f.property.comp_contMDiffOn hi).contDiffOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem density_continuousOn (a : M) :
    ContinuousOn (basisDensity g e a) (basisChartTarget e a) :=
  (coordinateDensity_continuousOn g e a).comp
    e.equivFunL.symm.continuous.continuousOn (fun _ hz => hz)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem density_pos (a : M) (z : Fin n → ℝ)
    (hz : z ∈ basisChartTarget e a) : 0 < basisDensity g e a z :=
  metricChartDensity_pos g e a _ ((chartAt E a).map_target hz)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem diag_nonneg (f : M → ℝ) (p : M) :
    0 ≤ g.inner p (globalGradient g f p) (globalGradient g f p) := by
  by_cases hz : globalGradient g f p = 0
  · simp only [hz, map_zero]; exact le_rfl
  · exact (g.pos p _ hz).le

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem energy_continuous (f : scalarAlgebra (E := E) (M := M)) :
    Continuous (fun p => g.inner p (globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p)) := by
  let U : NumStability.Analysis.Geometry.SmoothTangentField (𝓘(ℝ, E)) M :=
    ⟨globalGradient g (f : M → ℝ), globalGradient_contMDiff g _ f.property⟩
  exact (metricPairing_contMDiff g U U).continuous

private def totalEnergyDensity (f : scalarAlgebra (E := E) (M := M)) (p : M) : ℝ :=
  (f : M → ℝ) p ^ 2 +
    g.inner p (globalGradient g (f : M → ℝ) p) (globalGradient g (f : M → ℝ) p)

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem totalEnergyDensity_nonneg (f : scalarAlgebra (E := E) (M := M)) (p : M) :
    0 ≤ totalEnergyDensity g f p :=
  add_nonneg (sq_nonneg _) (diag_nonneg g _ p)

private theorem totalEnergyDensity_integral (f : scalarAlgebra (E := E) (M := M)) :
    (∫ p, totalEnergyDensity g f p ∂normalizedChartVolume g e) =
      ‖smoothEnergyVector g e f‖ ^ 2 := by
  have h1 : Integrable (fun p : M => (f : M → ℝ) p ^ 2) (normalizedChartVolume g e) :=
    ((f : C(M, ℝ)).continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun p : M => g.inner p (globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p)) (normalizedChartVolume g e) :=
    (energy_continuous g f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (∫ p, (f : M → ℝ) p ^ 2 +
    g.inner p (globalGradient g (f : M → ℝ) p) (globalGradient g (f : M → ℝ) p)
      ∂normalizedChartVolume g e) = ‖smoothEnergyVector g e f‖ ^ 2
  rw [integral_add h1 h2, smoothEnergyVector_norm_sq]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by ring)

/-- The literal compactly localized coordinate function, before any Lp quotient. -/
def raw (a : M) (χ : (Fin n → ℝ) → ℝ)
    (f : scalarAlgebra (E := E) (M := M)) (z : Fin n → ℝ) : ℝ :=
  χ z * basisCoordinateFunction e a (f : M → ℝ) z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem raw_support (a : M) (χ : (Fin n → ℝ) → ℝ)
    (f : scalarAlgebra (E := E) (M := M)) : tsupport (raw e a χ f) ⊆ tsupport χ :=
  tsupport_mul_subset_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem raw_compact (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hc : HasCompactSupport χ) (f : scalarAlgebra (E := E) (M := M)) :
    HasCompactSupport (raw e a χ f) := hc.mul_right

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem raw_smooth (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ basisChartTarget e a)
    (f : scalarAlgebra (E := E) (M := M)) : ContDiff ℝ ∞ (raw e a χ f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ basisChartTarget e a
  · exact ((hχ.contDiffOn.mul (coordinate_contDiffOn e a f)).contDiffAt
      ((basisChartTarget_isOpen e a).mem_nhds hz))
  · have hn : z ∉ tsupport χ := fun h => hz (hs h)
    have he : raw e a χ f =ᶠ[𝓝 z] 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hn)] with y hy
      simp only [raw, hy, zero_mul, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- `none` reads the value; `some j` reads the ORIGINAL coordinate derivative. -/
def jet (a : M) (χ : (Fin n → ℝ) → ℝ)
    (q : Option (Fin n)) (f : scalarAlgebra (E := E) (M := M)) : (Fin n → ℝ) → ℝ :=
  match q with
  | none => raw e a χ f
  | some j => fun z => fderiv ℝ (raw e a χ f) z (Pi.single j 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem jet_continuous (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ basisChartTarget e a)
    (q : Option (Fin n)) (f : scalarAlgebra (E := E) (M := M)) :
    Continuous (jet e a χ q f) := by
  cases q with
  | none => exact (raw_smooth e a χ hχ hs f).continuous
  | some j =>
    change Continuous (fun z => fderiv ℝ (raw e a χ f) z (Pi.single j (1 : ℝ)))
    exact ((raw_smooth e a χ hχ hs f).continuous_fderiv (by simp)).clm_apply continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem jet_support (a : M) (χ : (Fin n → ℝ) → ℝ)
    (q : Option (Fin n)) (f : scalarAlgebra (E := E) (M := M)) :
    tsupport (jet e a χ q f) ⊆ tsupport χ := by
  cases q with
  | none => exact raw_support e a χ f
  | some j =>
    change tsupport (fun z => fderiv ℝ (raw e a χ f) z (Pi.single j (1 : ℝ))) ⊆ tsupport χ
    exact (tsupport_fderiv_apply_subset ℝ
      (f := raw e a χ f) (Pi.single j (1 : ℝ))).trans (raw_support e a χ f)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem jet_memLp (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a)
    (q : Option (Fin n)) (f : scalarAlgebra (E := E) (M := M)) :
    MemLp (jet e a χ q f) 2 (Pi.basisFun ℝ (Fin n)).addHaar := by
  exact (jet_continuous e a χ hχ hs q f).memLp_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) (jet_support e a χ q f))

/-- One compact actual chart-density comparison, derived for every subsequent
continuous nonnegative manifold input. It is valid for empty K and n=0. -/
private theorem compact_pullback_bound (a : M) (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (hKT : K ⊆ basisChartTarget e a) :
    ∃ L ≥ (0 : ℝ), ∀ (H : M → ℝ), Continuous H → (∀ p, 0 ≤ H p) →
      (∫ z in K, H (basisInverseChart e a z) ∂(Pi.basisFun ℝ (Fin n)).addHaar) ≤
        L * ∫ p, H p ∂normalizedChartVolume g e := by
  obtain ⟨m, hm, hmρ⟩ := hK.exists_forall_le'
    ((density_continuousOn g e a).mono hKT) (fun z hz => density_pos g e a z (hKT hz))
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn
    ((density_continuousOn g e a).mono hKT)
  let D := 1 + |D₀|
  let s := ((selectedChartVolume g e) univ)⁻¹
  let q := s.toReal
  have hs0 : s ≠ 0 := ENNReal.inv_ne_zero.mpr
    (chartVolume_finite g e (selectedChartCover (E := E) (M := M))).ne
  have hsTop : s ≠ (⊤ : ℝ≥0∞) := ENNReal.inv_ne_top.mpr
    (chartVolume_pos g e (selectedChartCover (E := E) (M := M))).ne'
  have hq : 0 < q := ENNReal.toReal_pos hs0 hsTop
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(q * m)⁻¹, inv_nonneg.mpr (mul_nonneg hq.le hm.le), ?_⟩
  intro H hH hH0
  let ν : Measure (Fin n → ℝ) := volume.restrict K
  let ρ := basisDensity g e a
  let wν := ν.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hi : Integrable (fun z => H (basisInverseChart e a z)) ν :=
    (hH.comp_continuousOn ((inverse_continuousOn e a).mono hKT)).integrableOn_compact hK
  have hlow : ∀ᵐ z ∂ν, m ≤ ρ z :=
    (ae_restrict_mem hK.measurableSet).mono (fun z hz => hmρ z hz)
  have hupper : ∀ᵐ z ∂ν, ρ z ≤ D := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hnorm : |ρ z| ≤ D₀ := by simpa only [Real.norm_eq_abs] using hD₀ z hz
    have hDC : D₀ ≤ D := by dsimp [D]; linarith [le_abs_self D₀]
    exact (le_abs_self (ρ z)).trans (hnorm.trans hDC)
  have h1 := NumStability.MeasureTheory.BoundedDensityComparison.integral_energy_lower
    ν ρ m D hm.le hD hlow hupper _ hi (fun z => hH0 _)
  have htrans : (∫ p in basisInverseChart e a '' K, H p ∂normalizedChartVolume g e) =
      q * ∫ z, H (basisInverseChart e a z) ∂wν :=
    normalizedVolume_restrict_basis_box_integral g e a K hK hKT H hH
  have h2 : q * ∫ z, H (basisInverseChart e a z) ∂wν ≤
      ∫ p, H p ∂normalizedChartVolume g e := by
    rw [← htrans]
    exact setIntegral_le_integral
      (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall hH0)
  rw [standardBasis_addHaar_eq_volume]
  apply (le_inv_mul_iff₀ (mul_pos hq hm)).mpr
  calc
    (q * m) * ∫ z in K, H (basisInverseChart e a z) =
        q * (m * ∫ z, H (basisInverseChart e a z) ∂ν) := by ring
    _ ≤ q * ∫ z, H (basisInverseChart e a z) ∂wν :=
      mul_le_mul_of_nonneg_left h1 hq.le
    _ ≤ _ := h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_frame_bound (a : M) (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (hKT : K ⊆ basisChartTarget e a) :
    ∃ C ≥ (1 : ℝ), ∀ z ∈ K, ∀ j : Fin n, basisCoordinateMetric g e a z j j ≤ C := by
  have hG := (basisCoordinateMetric_contDiffOn g e a).continuousOn
  have hentry : ∀ j : Fin n, ContinuousOn (fun z => basisCoordinateMetric g e a z j j) K :=
    fun j => ((continuous_apply j).comp_continuousOn
      ((continuous_apply j).comp_continuousOn hG)).mono hKT
  choose B hB using fun j : Fin n => hK.exists_bound_of_continuousOn (hentry j)
  let C := 1 + ∑ j : Fin n, |B j|
  have hsum : 0 ≤ ∑ j : Fin n, |B j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C, by dsimp [C]; linarith, fun z hz j => ?_⟩
  have hj : |B j| ≤ ∑ i : Fin n, |B i| :=
    Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin n => |B i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  calc
    _ ≤ |basisCoordinateMetric g e a z j j| := le_abs_self _
    _ ≤ B j := by simpa only [Real.norm_eq_abs] using hB j z hz
    _ ≤ |B j| := le_abs_self _
    _ ≤ C := by dsimp [C]; linarith

/-- A uniform genuine core bound, before the scalar or derivative index is
chosen. The constant uses only the actual cutoff, metric, chart and measure. -/
theorem exists_jet_energy_bound (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) :
    ∃ K ≥ (0 : ℝ), ∀ q : Option (Fin n),
      ∀ f : scalarAlgebra (E := E) (M := M),
      ‖(jet_memLp e a χ hχ hc hs q f).toLp (jet e a χ q f)‖ ≤
        K * ‖smoothEnergyVector g e f‖ := by
  obtain ⟨L, hL, hlocal⟩ := compact_pullback_bound g e a (tsupport χ) hc hs
  obtain ⟨C, hC, hframe⟩ := exists_frame_bound g e a (tsupport χ) hc hs
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨B₀, hB₀⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨B₁, hB₁⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  let B := 1 + |B₀| + |B₁|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb₀ : ∀ z, |χ z| ≤ B := by
    intro z
    have h := hB₀ z
    simp only [Real.norm_eq_abs] at h
    dsimp [B]; linarith [le_abs_self B₀, abs_nonneg B₁]
  have hb₁ : ∀ z j, |fderiv ℝ χ z (Pi.single j 1)| ≤ B := by
    intro z j
    have hv : ‖(Pi.single j 1 : Fin n → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    have h := (fderiv ℝ χ z).le_opNorm (Pi.single j 1)
    have h' : |fderiv ℝ χ z (Pi.single j 1)| ≤ B₁ := by
      simpa only [Real.norm_eq_abs] using
        h.trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
          (by simpa only [mul_one] using hB₁ z))
    dsimp [B]; linarith [le_abs_self B₁, abs_nonneg B₀]
  let A := 2 * B ^ 2 * (C + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := 1 + A * L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun q f => ?_⟩
  have hiH : Integrable (fun z => totalEnergyDensity g f (basisInverseChart e a z))
      ((Pi.basisFun ℝ (Fin n)).addHaar.restrict (tsupport χ)) := by
    rw [standardBasis_addHaar_eq_volume]
    exact ((((f : C(M, ℝ)).continuous.pow 2).add (energy_continuous g f)).comp_continuousOn
      ((inverse_continuousOn e a).mono hs)).integrableOn_compact hc
  have hpoint : ∀ z ∈ tsupport χ,
      jet e a χ q f z ^ 2 ≤ A * totalEnergyDensity g f (basisInverseChart e a z) := by
    intro z hz
    have hE := diag_nonneg g (f : M → ℝ) (basisInverseChart e a z)
    have hχsq : χ z ^ 2 ≤ B ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hb₀ z)
    have hval : basisCoordinateFunction e a (f : M → ℝ) z ^ 2 ≤
        totalEnergyDensity g f (basisInverseChart e a z) := by
      dsimp [totalEnergyDensity, basisCoordinateFunction]; nlinarith
    cases q with
    | none =>
      change (χ z * basisCoordinateFunction e a (f : M → ℝ) z) ^ 2 ≤ _
      have hAC : B ^ 2 ≤ A := by
        calc
          B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
          _ ≤ B ^ 2 * (2 * (C + 1)) := mul_le_mul_of_nonneg_left
            (by linarith : (1 : ℝ) ≤ 2 * (C + 1)) (sq_nonneg B)
          _ = A := by dsimp [A]; ring
      have hH := totalEnergyDensity_nonneg g f (basisInverseChart e a z)
      calc
        _ = χ z ^ 2 * basisCoordinateFunction e a (f : M → ℝ) z ^ 2 := by ring
        _ ≤ B ^ 2 * basisCoordinateFunction e a (f : M → ℝ) z ^ 2 :=
          mul_le_mul_of_nonneg_right hχsq (sq_nonneg _)
        _ ≤ B ^ 2 * totalEnergyDensity g f (basisInverseChart e a z) :=
          mul_le_mul_of_nonneg_left hval (sq_nonneg B)
        _ ≤ _ := mul_le_mul_of_nonneg_right hAC hH
    | some j =>
      have hpartial := coordinate_partial_sq_le_metric g e a (f : M → ℝ)
        f.property z (hs hz) j
      have hpartial' : coordinatePartial (basisCoordinateFunction e a (f : M → ℝ)) j z ^ 2 ≤
          C * g.inner (basisInverseChart e a z)
            (globalGradient g (f : M → ℝ) (basisInverseChart e a z))
            (globalGradient g (f : M → ℝ) (basisInverseChart e a z)) := by
        exact hpartial.trans (by
          change coordinateEnergy g e a (f : M → ℝ) z * _ ≤ _
          simpa only [coordinateEnergy, mul_comm C] using
            mul_le_mul_of_nonneg_left (hframe z hz j) hE)
      have hdχ : (fderiv ℝ χ z (Pi.single j 1)) ^ 2 ≤ B ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hb₁ z j)
      have hrawD : jet e a χ (some j) f z =
          fderiv ℝ χ z (Pi.single j 1) * basisCoordinateFunction e a (f : M → ℝ) z +
            χ z * coordinatePartial (basisCoordinateFunction e a (f : M → ℝ)) j z := by
        have hfz := (coordinate_contDiffOn e a f).contDiffAt
          ((basisChartTarget_isOpen e a).mem_nhds (hs hz))
        change fderiv ℝ (χ * basisCoordinateFunction e a (f : M → ℝ)) z
            (Pi.single j (1 : ℝ)) =
          fderiv ℝ χ z (Pi.single j (1 : ℝ)) * basisCoordinateFunction e a (f : M → ℝ) z +
            χ z * fderiv ℝ (basisCoordinateFunction e a (f : M → ℝ)) z (Pi.single j (1 : ℝ))
        rw [fderiv_mul (hχ.differentiable (by simp) z) (hfz.differentiableAt (by simp))]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hrawD]
      have hsqsum : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 :=
        fun x y => by nlinarith [sq_nonneg (x - y)]
      have hfirst := mul_le_mul_of_nonneg_right hdχ
        (sq_nonneg (basisCoordinateFunction e a (f : M → ℝ) z))
      have hsecond := mul_le_mul_of_nonneg_right hχsq
        (sq_nonneg (coordinatePartial (basisCoordinateFunction e a (f : M → ℝ)) j z))
      have hthird := mul_le_mul_of_nonneg_left hpartial' (sq_nonneg B)
      calc
        _ ≤ 2 * (fderiv ℝ χ z (Pi.single j 1) *
              basisCoordinateFunction e a (f : M → ℝ) z) ^ 2 +
            2 * (χ z * coordinatePartial (basisCoordinateFunction e a (f : M → ℝ)) j z) ^ 2 :=
          hsqsum _ _
        _ = 2 * ((fderiv ℝ χ z (Pi.single j 1)) ^ 2 *
              basisCoordinateFunction e a (f : M → ℝ) z ^ 2) +
            2 * (χ z ^ 2 * coordinatePartial (basisCoordinateFunction e a (f : M → ℝ)) j z ^ 2) := by ring
        _ ≤ 2 * (B ^ 2 * basisCoordinateFunction e a (f : M → ℝ) z ^ 2) +
            2 * (B ^ 2 * (C * g.inner (basisInverseChart e a z)
              (globalGradient g (f : M → ℝ) (basisInverseChart e a z))
              (globalGradient g (f : M → ℝ) (basisInverseChart e a z)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num))
            (mul_le_mul_of_nonneg_left (hsecond.trans hthird) (by norm_num))
        _ ≤ _ := by
          have h₁ : 0 ≤ 2 * B ^ 2 * C *
              basisCoordinateFunction e a (f : M → ℝ) z ^ 2 := by positivity
          have h₂ : 0 ≤ 2 * B ^ 2 * g.inner (basisInverseChart e a z)
              (globalGradient g (f : M → ℝ) (basisInverseChart e a z))
              (globalGradient g (f : M → ℝ) (basisInverseChart e a z)) :=
            mul_nonneg (by positivity) hE
          dsimp [A, totalEnergyDensity, basisCoordinateFunction] at *
          nlinarith only [h₁, h₂]
  have hmem := jet_memLp e a χ hχ hc hs q f
  have hnorm : ‖hmem.toLp (jet e a χ q f)‖ ^ 2 =
      ∫ z, jet e a χ q f z ^ 2 ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with z hz
    change hmem.toLp _ z * hmem.toLp _ z = _
    rw [hz]; ring
  have hsq : ‖hmem.toLp (jet e a χ q f)‖ ^ 2 ≤
      (A * L) * ‖smoothEnergyVector g e f‖ ^ 2 := by
    rw [hnorm]
    calc
      _ = ∫ z in tsupport χ, jet e a χ q f z ^ 2 ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (fun h => hz (jet_support e a χ q f h))]
        norm_num
      _ ≤ ∫ z in tsupport χ, A * totalEnergyDensity g f (basisInverseChart e a z)
          ∂(Pi.basisFun ℝ (Fin n)).addHaar :=
        integral_mono_ae hmem.integrable_sq.restrict (hiH.const_mul A)
          ((ae_restrict_mem (isClosed_tsupport χ).measurableSet).mono (fun z hz => hpoint z hz))
      _ = A * ∫ z in tsupport χ, totalEnergyDensity g f (basisInverseChart e a z)
          ∂(Pi.basisFun ℝ (Fin n)).addHaar := integral_const_mul _ _
      _ ≤ A * (L * ∫ p, totalEnergyDensity g f p ∂normalizedChartVolume g e) :=
        mul_le_mul_of_nonneg_left
          (hlocal _ (((f : C(M, ℝ)).continuous.pow 2).add (energy_continuous g f))
            (totalEnergyDensity_nonneg g f)) hA
      _ = _ := by rw [totalEnergyDensity_integral]; ring
  have hAK : A * L ≤ K ^ 2 := by
    dsimp [K]
    nlinarith [mul_nonneg hA hL, sq_nonneg (A * L)]
  have hlast := hsq.trans (mul_le_mul_of_nonneg_right hAK (sq_nonneg ‖smoothEnergyVector g e f‖))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    (by simpa only [mul_pow] using hlast)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem raw_add (a : M) (χ : (Fin n → ℝ) → ℝ)
    (f h : scalarAlgebra (E := E) (M := M)) :
    raw e a χ (f + h) = raw e a χ f + raw e a χ h := by
  ext z
  change χ z * ((f : M → ℝ) (basisInverseChart e a z) +
      (h : M → ℝ) (basisInverseChart e a z)) =
    χ z * (f : M → ℝ) (basisInverseChart e a z) +
      χ z * (h : M → ℝ) (basisInverseChart e a z)
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem raw_smul (a : M) (χ : (Fin n → ℝ) → ℝ)
    (c : ℝ) (f : scalarAlgebra (E := E) (M := M)) :
    raw e a χ (c • f) = c • raw e a χ f := by
  ext z
  change χ z * (c * (f : M → ℝ) (basisInverseChart e a z)) =
    c * (χ z * (f : M → ℝ) (basisInverseChart e a z))
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem jet_add (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ basisChartTarget e a)
    (q : Option (Fin n)) (f h : scalarAlgebra (E := E) (M := M)) :
    jet e a χ q (f + h) = jet e a χ q f + jet e a χ q h := by
  cases q with
  | none => exact raw_add e a χ f h
  | some j =>
    ext z
    change fderiv ℝ (raw e a χ (f + h)) z (Pi.single j 1) = _
    rw [raw_add, fderiv_add
      ((raw_smooth e a χ hχ hs f).differentiable (by simp) z)
      ((raw_smooth e a χ hχ hs h).differentiable (by simp) z)]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem jet_smul (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ basisChartTarget e a)
    (q : Option (Fin n)) (c : ℝ) (f : scalarAlgebra (E := E) (M := M)) :
    jet e a χ q (c • f) = c • jet e a χ q f := by
  cases q with
  | none => exact raw_smul e a χ c f
  | some j =>
    ext z
    change fderiv ℝ (raw e a χ (c • f)) z (Pi.single j 1) = _
    rw [raw_smul, fderiv_const_smul
      ((raw_smooth e a χ hχ hs f).differentiable (by simp) z)]
    rfl

private def coreJet (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (q : Option (Fin n)) :
    scalarAlgebra (E := E) (M := M) →ₗ[ℝ] HaarL2 n where
  toFun f := (jet_memLp e a χ hχ hc hs q f).toLp (jet e a χ q f)
  map_add' f h := by
    apply Lp.ext
    filter_upwards [(jet_memLp e a χ hχ hc hs q (f + h)).coeFn_toLp,
      (jet_memLp e a χ hχ hc hs q f).coeFn_toLp,
      (jet_memLp e a χ hχ hc hs q h).coeFn_toLp,
      Lp.coeFn_add ((jet_memLp e a χ hχ hc hs q f).toLp _)
        ((jet_memLp e a χ hχ hc hs q h).toLp _)] with z hz hf hh hadd
    calc
      (jet_memLp e a χ hχ hc hs q (f + h)).toLp _ z = jet e a χ q (f + h) z := hz
      _ = jet e a χ q f z + jet e a χ q h z := congrFun (jet_add e a χ hχ hs q f h) z
      _ = (jet_memLp e a χ hχ hc hs q f).toLp _ z +
          (jet_memLp e a χ hχ hc hs q h).toLp _ z := congrArg₂ (fun x y : ℝ => x + y) hf.symm hh.symm
      _ = ((jet_memLp e a χ hχ hc hs q f).toLp _ +
          (jet_memLp e a χ hχ hc hs q h).toLp _) z := hadd.symm
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(jet_memLp e a χ hχ hc hs q (c • f)).coeFn_toLp,
      (jet_memLp e a χ hχ hc hs q f).coeFn_toLp,
      Lp.coeFn_smul c ((jet_memLp e a χ hχ hc hs q f).toLp _)] with z hz hf hsmul
    change (jet_memLp e a χ hχ hc hs q (c • f)).toLp _ z =
      (c • (jet_memLp e a χ hχ hc hs q f).toLp _) z
    rw [hsmul]
    change (jet_memLp e a χ hχ hc hs q (c • f)).toLp _ z =
      c * (jet_memLp e a χ hχ hc hs q f).toLp _ z
    rw [hz, hf]
    exact congrFun (jet_smul e a χ hχ hs q c f) z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem coreJet_ae (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (q : Option (Fin n))
    (f : scalarAlgebra (E := E) (M := M)) :
    (coreJet e a χ hχ hc hs q f : (Fin n → ℝ) → ℝ) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
      jet e a χ q f := (jet_memLp e a χ hχ hc hs q f).coeFn_toLp

/-- The actual smooth energy map into the EXISTING completion. -/
def smoothEmbedding : scalarAlgebra (E := E) (M := M) →ₗ[ℝ] energyHilbert g e :=
  (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ]
    energyHilbert g e).toLinearMap.comp (smoothEnergyVectorLinear g e)

private theorem smoothEmbedding_denseRange : DenseRange (smoothEmbedding g e) := by
  have hsurj : Function.Surjective (smoothEnergyVector g e) := by
    intro u
    obtain ⟨f, hf⟩ := u.value.property
    refine ⟨f, ?_⟩
    apply EnergyVector.ext
    apply Subtype.ext
    exact hf
  exact UniformSpace.Completion.denseRange_coe.comp hsurj.denseRange
    (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ]
      energyHilbert g e).continuous

/-- Actual norm-controlled extension, not a chosen coordinate weak derivative. -/
def readout (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (q : Option (Fin n)) :
    energyHilbert g e →L[ℝ] HaarL2 n :=
  (coreJet e a χ hχ hc hs q).extendOfNorm (smoothEmbedding g e)

theorem readout_on_smooth (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (q : Option (Fin n))
    (f : scalarAlgebra (E := E) (M := M)) :
    readout g e a χ hχ hc hs q (smoothEmbedding g e f) = coreJet e a χ hχ hc hs q f := by
  obtain ⟨K, _, hK⟩ := exists_jet_energy_bound g e a χ hχ hc hs
  exact LinearMap.extendOfNorm_eq (smoothEmbedding_denseRange g e)
    ⟨K, fun h => by
      change ‖(jet_memLp e a χ hχ hc hs q h).toLp (jet e a χ q h)‖ ≤
        K * ‖((smoothEnergyVector g e h : EnergyVector (actualOperator g e)) : energyHilbert g e)‖
      rw [UniformSpace.Completion.norm_coe]
      exact hK q h⟩ f

/-- One actual operator bound simultaneously controls the value and all
directional readouts. No scalar/field norm is changed. -/
theorem exists_readout_bound (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) :
    ∃ K ≥ (0 : ℝ), ∀ q : Option (Fin n), ∀ U : energyHilbert g e,
      ‖readout g e a χ hχ hc hs q U‖ ≤ K * ‖U‖ := by
  obtain ⟨K, hK, hb⟩ := exists_jet_energy_bound g e a χ hχ hc hs
  refine ⟨K, hK, fun q U => ?_⟩
  exact LinearMap.norm_extendOfNorm_apply_le (smoothEmbedding_denseRange g e) K
    (fun f => by
      change ‖(jet_memLp e a χ hχ hc hs q f).toLp (jet e a χ q f)‖ ≤
        K * ‖((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) : energyHilbert g e)‖
      rw [UniformSpace.Completion.norm_coe]
      exact hb q f) U

/-- The completion does not introduce values outside the actual compact cutoff. -/
theorem readout_zero_off_support (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (q : Option (Fin n))
    (U : energyHilbert g e) :
    ∀ᵐ z ∂(Pi.basisFun ℝ (Fin n)).addHaar,
      z ∉ tsupport χ → readout g e a χ hχ hc hs q U z = 0 := by
  let ν := (Pi.basisFun ℝ (Fin n)).addHaar
  let T := (tsupport χ)ᶜ
  let L := (restriction ν T).comp (readout g e a χ hχ hc hs q)
  have hz : L U = 0 := by
    refine (smoothEmbedding_denseRange g e).induction_on U
      (isClosed_eq L.continuous continuous_const) ?_
    intro f
    apply Lp.ext
    have hr := restriction_ae ν T (coreJet e a χ hχ hc hs q f)
    have hraw : (coreJet e a χ hχ hc hs q f : (Fin n → ℝ) → ℝ) =ᵐ[ν.restrict T]
        jet e a χ q f := ae_restrict_of_ae (s := T) (coreJet_ae e a χ hχ hc hs q f)
    change (restriction ν T (readout g e a χ hχ hc hs q (smoothEmbedding g e f)) :
      (Fin n → ℝ) → ℝ) =ᵐ[ν.restrict T] (0 : Lp ℝ 2 (ν.restrict T))
    rw [readout_on_smooth]
    filter_upwards [hr, hraw, ae_restrict_mem (isClosed_tsupport χ).measurableSet.compl,
      Lp.coeFn_zero ℝ 2 (ν.restrict T)] with z hr hraw hmem hzero
    rw [hr, hraw, hzero]
    exact image_eq_zero_of_notMem_tsupport (fun h => hmem (jet_support e a χ q f h))
  have hres := restriction_ae ν T (readout g e a χ hχ hc hs q U)
  have heq : ∀ᵐ z ∂ν.restrict T, readout g e a χ hχ hc hs q U z = 0 := by
    have hzero := Lp.coeFn_zero ℝ 2 (ν.restrict T)
    change restriction ν T (readout g e a χ hχ hc hs q U) = 0 at hz
    rw [hz] at hres
    exact hres.symm.trans hzero
  exact (ae_restrict_iff' (isClosed_tsupport χ).measurableSet.compl).mp heq

omit nonemptyM in
/-- Positive actual chart density transfers any actual global AE property to
original Haar measure on a compact subset of the actual chart target. There
is no assumption that a total chart inverse is globally measurable. -/
theorem ae_inverse_on_compact (a : M) (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (hKT : K ⊆ basisChartTarget e a)
    {P : M → Prop} (hP : ∀ᵐ p ∂normalizedChartVolume g e, P p) :
    ∀ᵐ z ∂((Pi.basisFun ℝ (Fin n)).addHaar.restrict K), P (basisInverseChart e a z) := by
  let F := basisInverseChart e a
  let ν : Measure (Fin n → ℝ) := volume.restrict K
  let ρ := fun z => ENNReal.ofReal (basisDensity g e a z)
  have hρ : AEMeasurable ρ ν :=
    (((density_continuousOn g e a).mono hKT).aemeasurable hK.measurableSet).ennreal_ofReal
  have hi : AEMeasurable F ν :=
    ((inverse_continuousOn e a).mono hKT).aemeasurable hK.measurableSet
  have hiw : AEMeasurable F (ν.withDensity ρ) :=
    ⟨hi.mk F, hi.measurable_mk,
      hi.ae_eq_mk.filter_mono (withDensity_absolutelyContinuous _ _).ae_le⟩
  have hs0 : ((selectedChartVolume g e) univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr
    (chartVolume_finite g e (selectedChartCover (E := E) (M := M))).ne
  have hres := ae_restrict_of_ae (s := F '' K) hP
  rw [normalizedVolume_restrict_basis_box g e a K hK hKT] at hres
  have hmap : ∀ᵐ p ∂Measure.map F (ν.withDensity ρ), P p :=
    (Measure.ae_ennreal_smul_measure_iff hs0).mp hres
  have hpull : ∀ᵐ z ∂ν.withDensity ρ, P (F z) := ae_of_ae_map hiw hmap
  have hcond := (ae_withDensity_iff' hρ).mp hpull
  rw [standardBasis_addHaar_eq_volume]
  filter_upwards [hcond, ae_restrict_mem hK.measurableSet] with z hz hzK
  exact hz (ENNReal.ofReal_ne_zero_iff.mpr (density_pos g e a z (hKT hzK)))

omit [T2Space M] in
private theorem smoothInclusion_ae (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e) (f := (f : C(M, ℝ)))

private theorem exists_smooth_energy_sequence (U : energyHilbert g e) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
      Tendsto (fun k => smoothEmbedding g e (f k)) atTop (𝓝 U) := by
  obtain ⟨v, hvr, hv⟩ := mem_closure_iff_seq_limit.mp ((smoothEmbedding_denseRange g e) U)
  choose f hf using hvr
  refine ⟨f, ?_⟩
  have heq : (fun k => smoothEmbedding g e (f k)) = v := funext hf
  rw [heq]
  exact hv

/-- Literal readout of the SAME actual included class. AE chart transport and
two genuine L2 subsequences prove the identification; it is not a callback. -/
theorem value_readout_ae (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (U : energyHilbert g e) :
    (readout g e a χ hχ hc hs none U : (Fin n → ℝ) → ℝ)
      =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
        fun z => χ z * energyInclusion g e U (basisInverseChart e a z) := by
  obtain ⟨f, hf⟩ := exists_smooth_energy_sequence g e U
  have hIf : Tendsto (fun k => smoothInclusion g e (f k)) atTop
      (𝓝 (energyInclusion g e U)) := by
    have h := (energyInclusion g e).continuous.continuousAt.tendsto.comp hf
    change Tendsto (fun k => energyInclusion g e
      ((smoothEnergyVector g e (f k) : EnergyVector (actualOperator g e)) : energyHilbert g e))
      atTop (𝓝 (energyInclusion g e U)) at h
    simpa only [energyInclusion_on_smooth] using h
  obtain ⟨s, hsmono, hsAE⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hIf).exists_seq_tendsto_ae
  have hcoreAE : ∀ᵐ p ∂normalizedChartVolume g e,
      ∀ k : ℕ, smoothInclusion g e (f k) p = (f k : M → ℝ) p :=
    ae_all_iff.mpr (fun k => smoothInclusion_ae g e (f k))
  have hglobal : ∀ᵐ p ∂normalizedChartVolume g e,
      Tendsto (fun k => (f (s k) : M → ℝ) p) atTop (𝓝 (energyInclusion g e U p)) := by
    filter_upwards [hsAE, hcoreAE] with p hp hc
    simpa only [hc] using hp
  have hpull := ae_inverse_on_compact g e a (tsupport χ) hc hs hglobal
  have hWf : Tendsto (fun k => coreJet e a χ hχ hc hs none (f (s k))) atTop
      (𝓝 (readout g e a χ hχ hc hs none U)) := by
    have h := (readout g e a χ hχ hc hs none).continuous.continuousAt.tendsto.comp
      (hf.comp hsmono.tendsto_atTop)
    change Tendsto (fun k => readout g e a χ hχ hc hs none (smoothEmbedding g e (f (s k))))
      atTop (𝓝 (readout g e a χ hχ hc hs none U)) at h
    simpa only [readout_on_smooth] using h
  obtain ⟨t, htmono, htAE⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hWf).exists_seq_tendsto_ae
  have hreadAE : ∀ᵐ z ∂(Pi.basisFun ℝ (Fin n)).addHaar,
      ∀ k : ℕ, coreJet e a χ hχ hc hs none (f (s (t k))) z =
        χ z * (f (s (t k)) : M → ℝ) (basisInverseChart e a z) :=
    ae_all_iff.mpr (fun k => coreJet_ae e a χ hχ hc hs none (f (s (t k))))
  have hpull' := (ae_restrict_iff' (isClosed_tsupport χ).measurableSet).mp hpull
  filter_upwards [htAE, hreadAE, hpull',
    readout_zero_off_support g e a χ hχ hc hs none U] with z hz hread hp hzero
  by_cases hzK : z ∈ tsupport χ
  · have hlim : Tendsto (fun k : ℕ => χ z * (f (s (t k)) : M → ℝ) (basisInverseChart e a z))
        atTop (𝓝 (χ z * energyInclusion g e U (basisInverseChart e a z))) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => χ z) atTop (𝓝 (χ z))).mul
        ((hp hzK).comp htmono.tendsto_atTop)
    have hlim' : Tendsto (fun k => coreJet e a χ hχ hc hs none (f (s (t k))) z)
        atTop (𝓝 (χ z * energyInclusion g e U (basisInverseChart e a z))) := by
      simpa only [hread] using hlim
    exact tendsto_nhds_unique hz hlim'
  · rw [hzero hzK, image_eq_zero_of_notMem_tsupport hzK, zero_mul]

private def testClass (ψ : (Fin n → ℝ) → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ) : HaarL2 n :=
  (hψ.memLp_of_hasCompactSupport hcψ).toLp ψ

private theorem testClass_ae (ψ : (Fin n → ℝ) → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ) :
    (testClass ψ hψ hcψ : (Fin n → ℝ) → ℝ) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar] ψ :=
  (hψ.memLp_of_hasCompactSupport hcψ).coeFn_toLp

private theorem inner_testClass (U : HaarL2 n) (ψ : (Fin n → ℝ) → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    inner ℝ U (testClass ψ hψ hcψ) = ∫ z, U z * ψ z ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testClass_ae ψ hψ hcψ] with z hz
  simp only [hz, RCLike.inner_apply, conj_trivial]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem core_inner_test (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (q : Option (Fin n))
    (f : scalarAlgebra (E := E) (M := M))
    (ψ : (Fin n → ℝ) → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    inner ℝ (coreJet e a χ hχ hc hs q f) (testClass ψ hψ hcψ) =
      ∫ z, jet e a χ q f z * ψ z ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
  rw [inner_testClass]
  apply integral_congr_ae
  filter_upwards [coreJet_ae e a χ hχ hc hs q f] with z hz
  exact congrArg (fun r : ℝ => r * ψ z) hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem core_compact_test_ibp (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a)
    (f : scalarAlgebra (E := E) (M := M)) (j : Fin n)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ z, raw e a χ f z * fderiv ℝ ψ z (Pi.single j 1)
      ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
    -(∫ z, fderiv ℝ (raw e a χ f) z (Pi.single j 1) * ψ z
      ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
  let F := raw e a χ f
  let v := (Pi.single j 1 : Fin n → ℝ)
  have hF : ContDiff ℝ ∞ F := raw_smooth e a χ hχ hs f
  have hcF : HasCompactSupport F := raw_compact e a χ hc f
  have hi₁ : Integrable (fun z => F z * fderiv ℝ ψ z v)
      (Pi.basisFun ℝ (Fin n)).addHaar :=
    (hF.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous (fun _ : Fin n → ℝ => v)))).integrable_of_hasCompactSupport
        hcF.mul_right
  have hi₂ : Integrable (fun z => fderiv ℝ F z v * ψ z)
      (Pi.basisFun ℝ (Fin n)).addHaar :=
    (((hF.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous (fun _ : Fin n → ℝ => v))).mul hψ.continuous).integrable_of_hasCompactSupport
        hcψ.mul_left
  have hz := NumStability.Analysis.Geometry.EuclideanWeightedDivergence.integral_fderiv_apply_eq_zero
    (Pi.basisFun ℝ (Fin n)).addHaar (fun z => F z * ψ z)
    ((hF.mul hψ).of_le (by simp)) hcF.mul_right v
  have hD : (fun z => fderiv ℝ (F * ψ) z v) =
      (fun z => F z * fderiv ℝ ψ z v + fderiv ℝ F z v * ψ z) := by
    ext z
    rw [fderiv_mul (hF.differentiable (by simp) z) (hψ.differentiable (by simp) z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  change (∫ z, fderiv ℝ (F * ψ) z v ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 0 at hz
  rw [hD, integral_add hi₁ hi₂] at hz
  change (∫ z, F z * fderiv ℝ ψ z v ∂(Pi.basisFun ℝ (Fin n)).addHaar) = _
  linarith

private theorem readout_compact_test_inner (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (j : Fin n)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (U : energyHilbert g e) :
    inner ℝ (readout g e a χ hχ hc hs none U)
      (testClass (fun z => fderiv ℝ ψ z (Pi.single j 1))
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hcψ.fderiv_apply ℝ (Pi.single j 1))) =
      -inner ℝ (readout g e a χ hχ hc hs (some j) U)
        (testClass ψ hψ.continuous hcψ) := by
  refine (smoothEmbedding_denseRange g e).induction_on U ?_ ?_
  · exact isClosed_eq
      ((readout g e a χ hχ hc hs none).continuous.inner continuous_const)
      (((readout g e a χ hχ hc hs (some j)).continuous.inner continuous_const).neg)
  · intro f
    rw [readout_on_smooth, readout_on_smooth, core_inner_test, core_inner_test]
    exact core_compact_test_ibp e a χ hχ hc hs f j ψ hψ hcψ

/-- Literal weak coordinate derivative on the ORIGINAL full Haar space.
The test is arbitrary smooth compact support, not restricted by the chart;
the localized value and derivative already vanish off the actual cutoff. -/
theorem readout_weak_derivative (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (j : Fin n)
    (U : energyHilbert g e)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ z, readout g e a χ hχ hc hs none U z * fderiv ℝ ψ z (Pi.single j 1)
      ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
    -(∫ z, readout g e a χ hχ hc hs (some j) U z * ψ z
      ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
  have h := readout_compact_test_inner g e a χ hχ hc hs j ψ hψ hcψ U
  rw [inner_testClass, inner_testClass] at h
  exact h

/-- The actual localized chart representative of every genuine energy vector
is itself Haar-L2; no regularity of a chosen global Lp representative is used. -/
theorem localized_value_memLp (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (U : energyHilbert g e) :
    MemLp (fun z => χ z * energyInclusion g e U (basisInverseChart e a z)) 2
      (Pi.basisFun ℝ (Fin n)).addHaar :=
  (memLp_congr_ae (value_readout_ae g e a χ hχ hc hs U)).mp
    (Lp.memLp (readout g e a χ hχ hc hs none U))

/-- Weak derivative of the literal cutoff-times-SAME-inclusion coordinate
function. Every field on the right is a constructed continuous linear map. -/
theorem localized_value_weak_derivative (a : M) (χ : (Fin n → ℝ) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ basisChartTarget e a) (j : Fin n)
    (U : energyHilbert g e)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ z, (χ z * energyInclusion g e U (basisInverseChart e a z)) *
      fderiv ℝ ψ z (Pi.single j 1) ∂(Pi.basisFun ℝ (Fin n)).addHaar) =
    -(∫ z, readout g e a χ hχ hc hs (some j) U z * ψ z
      ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
  calc
    _ = ∫ z, readout g e a χ hχ hc hs none U z * fderiv ℝ ψ z (Pi.single j 1)
        ∂(Pi.basisFun ℝ (Fin n)).addHaar := by
      apply integral_congr_ae
      filter_upwards [value_readout_ae g e a χ hχ hc hs U] with z hz
      rw [hz]
    _ = _ := readout_weak_derivative g e a χ hχ hc hs j U ψ hψ hcψ

end NumStability.Geometry.Manifold.RiemannianEnergyCoordinateWeakGradient
