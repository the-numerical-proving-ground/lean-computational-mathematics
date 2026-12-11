import ComputationalMathematics.Geometry.Manifold.RiemannianMollifiedPatchEnergy
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyHilbert
import ComputationalMathematics.Analysis.InnerProductSpace.HilbertWeakStrongEnergyLimits
import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianClosedGraph
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Order.Filter.Finite

/-!
# Actual finite-chart energy assembly and the shifted-annihilator lift

The actual smooth map into
the EXISTING energy carrier is proved linear through its underlying domain
value, with no new norm or scalar instance. Each genuine partition piece has
a bounded L2 localization image and the derived eventual gradient bound for
the SAME fixed outer input. The exact smooth energy norm identity and actual
finite norm_sum_le give one total norm bound BEFORE the sequence index.

The actual smooth approximants have images converging strongly to the SAME
original w. Genuine Hilbert weak compactness and supporting-plane energy
closure then construct a vector above w in the EXISTING energy completion.
Actual completed-core duality makes a shifted-range annihilator orthogonal
to every smooth energy vector; actual completion density forces it to zero.
Consequently the actual shifted-smooth range is dense, and the existing
resolvent graph-closure criterion loses its now-proved range condition.

The only equation hypothesis in the energy estimates is the actual global
shifted annihilator against actual smooth tests. No energy, H1, weak limit,
compactness, approximation, PDE, graph-density or coercivity profile is a
premise. Kernel smoothness/compactness/nonnegativity/unit mass and a genuine
finite chart cover are ordinary data used by the explicit parent producers.
All finite dimensions including zero and all original norms are retained;
there is no connectedness or orientability assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal
namespace NumStability.Geometry.Manifold.RiemannianAnnihilatorEnergyLift

open SmoothScalarDensity RiemannianSmoothL2Core RiemannianLaplacianL2
open RiemannianLaplacianSmoothLinear RiemannianEnergyHilbert RiemannianVolumeGluing
open RiemannianVolumeMass FiniteModelRiemannianGradient
open FiniteEllipticChartPartition RiemannianFiniteChartMollification
open RiemannianMollifiedPatchEnergy RiemannianChartGradientEnergy RiemannianChartL2Localization
open BasisChartCoordinates BasisChartDifferentialTransport
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open NumStability.Analysis.InnerProductSpace.DirichletEnergyEmbedding
open NumStability.Analysis.InnerProductSpace.HilbertWeakEnergyClosure
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
open NumStability.Analysis.PartialDifferentialEquations.HaarMollificationL2
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

/-- The actual smooth energy map is linear in the OLD energy carrier;
only the algebraic domain value is compared. No norm instance is changed. -/
def smoothEnergyVectorLinear : scalarAlgebra (E := E) (M := M) →ₗ[ℝ]
    EnergyVector (actualOperator g e) where
  toFun := smoothEnergyVector g e
  map_add' := by
    intro f h
    apply EnergyVector.ext
    apply Subtype.ext
    change smoothInclusion g e (f + h) = smoothInclusion g e f + smoothInclusion g e h
    exact (smoothInclusion g e).map_add f h
  map_smul' := by
    intro c f
    apply EnergyVector.ext
    apply Subtype.ext
    change smoothInclusion g e (c • f) = c • smoothInclusion g e f
    exact (smoothInclusion g e).map_smul c f

/-- Actual finite sums commute with the actual smooth energy representative. -/
theorem smoothEnergyVector_sum {J : Type*} (s : Finset J)
    (f : J → scalarAlgebra (E := E) (M := M)) :
    smoothEnergyVector g e (∑ j ∈ s, f j) = ∑ j ∈ s, smoothEnergyVector g e (f j) :=
  map_sum (smoothEnergyVectorLinear g e) f s

private theorem smoothEnergyVector_surjective :
    Function.Surjective (smoothEnergyVector g e) := by
  intro u
  obtain ⟨f, hf⟩ := u.value.property
  refine ⟨f, ?_⟩
  apply EnergyVector.ext
  apply Subtype.ext
  exact hf

variable (C : EllipticChartCover (M := M) e)

omit [MeasurableSpace E] [BorelSpace E] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoff_pullback (i : Fin C.count) (f : (Fin n → ℝ) → ℝ) (p : M) :
    supportedPullback e (C.center i) (fun z => coordinateCutoff e C i z * f z) p =
      partition e C i p * f (e.equivFunL ((chartAt E (C.center i)) p)) := by
  by_cases hp : p ∈ (chartAt E (C.center i)).source
  · have hz : e.equivFunL ((chartAt E (C.center i)) p) ∈ basisChartTarget e (C.center i) := by
      simpa only [basisChartTarget, mem_preimage, e.equivFunL.symm_apply_apply] using
        (chartAt E (C.center i)).map_source hp
    have hcoord : chartCoordinates e (C.center i) p =
        e.equivFunL ((chartAt E (C.center i)) p) := by
      classical
      exact Set.piecewise_eq_of_mem _ _ _ hp
    have hi : basisInverseChart e (C.center i)
        (e.equivFunL ((chartAt E (C.center i)) p)) = p := by
      change (chartAt E (C.center i)).symm
        (e.equivFunL.symm (e.equivFunL ((chartAt E (C.center i)) p))) = p
      rw [e.equivFunL.symm_apply_apply, (chartAt E (C.center i)).left_inv hp]
    simp only [supportedPullback, indicator_of_mem hp, Function.comp_apply,
      hcoord, coordinateCutoff, indicator_of_mem hz, hi]
  · have hzero : partition e C i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hp (partition_subordinate e C i hs).1)
    simp only [supportedPullback, indicator_of_notMem hp, hzero, zero_mul]

variable (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ)
  (hc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
  (hκ1 : (∫ z, κ z ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1)

private theorem piece_class_ae (w : Lp ℝ 2 (normalizedChartVolume g e))
    (k : ℕ) (i : Fin C.count) :
    (localization g e C i
      (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k
        (localInput g e C i w)) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      rawPiece g e C κ w k i := by
  let a := C.center i
  let σ := coordinateCutoff e C i
  let u := localInput g e C i w
  let m := mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k u
  have hAC : metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) ≪
      (Pi.basisFun ℝ (Fin n)).addHaar :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hh := hAC.ae_le (mollifier_ae (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k u)
  have hprod : (fun z => σ z * m z) =ᵐ[
      metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)]
      (fun z => σ z * ∫ y, u y * kernel κ k (z - y) ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
    filter_upwards [hh] with z hz
    rw [hz]
  have he := supportedPullback_congr_of_coordinate_ae g e a hprod
  filter_upwards [cutoffL2_ae g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2 m,
    he] with p hp he
  change cutoffL2 g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2 m p = _
  rw [hp, he, cutoff_pullback e C i]
  rfl

/-- The genuine smooth scalar representing one literal partition term. -/
def smoothPiece (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) (i : Fin C.count) :
    scalarAlgebra (E := E) (M := M) :=
  ⟨⟨rawPiece g e C κ w k i,
    (rawPiece_contMDiff g e C κ hκ hc hκ0 hκ1 w k i).continuous⟩,
    rawPiece_contMDiff g e C κ hκ hc hκ0 hκ1 w k i⟩

/-- This is the SAME localization class of the SAME fixed outer input. -/
theorem smoothPiece_inclusion (w : Lp ℝ 2 (normalizedChartVolume g e))
    (k : ℕ) (i : Fin C.count) :
    smoothInclusion g e (smoothPiece g e C κ hκ hc hκ0 hκ1 w k i) =
      localization g e C i (mollifier (Pi.basisFun ℝ (Fin n)).addHaar
        κ hκ hc hκ0 hκ1 k (localInput g e C i w)) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e)
    (smoothPiece g e C κ hκ hc hκ0 hκ1 w k i : C(M, ℝ)),
    piece_class_ae g e C κ hκ hc hκ0 hκ1 w k i] with p hp he
  change smoothInclusion g e (smoothPiece g e C κ hκ hc hκ0 hκ1 w k i) p =
    rawPiece g e C κ w k i p at hp
  rw [hp]
  exact he.symm

private theorem smoothApproximation_eq_sum (w : Lp ℝ 2 (normalizedChartVolume g e))
    (k : ℕ) :
    smoothApproximation g e C κ hκ hc hκ0 hκ1 w k =
      ∑ i : Fin C.count, smoothPiece g e C κ hκ hc hκ0 hκ1 w k i := by
  ext p
  simp [smoothApproximation, smoothPiece]

/-- The actual finite sum equality holds in the existing energy carrier. -/
theorem smoothApproximation_energyVector_eq_sum
    (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) :
    smoothEnergyVector g e (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k) =
      ∑ i : Fin C.count,
        smoothEnergyVector g e (smoothPiece g e C κ hκ hc hκ0 hκ1 w k i) := by
  rw [smoothApproximation_eq_sum, smoothEnergyVector_sum]

/-- The actual smooth norm formula, actual localization CLM and derived
per-patch intrinsic energy give a bound BEFORE the sequence index is chosen. -/
theorem exists_eventual_piece_energy_norm_bound
    (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0)
    (i : Fin C.count) :
    ∃ R ≥ (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ‖smoothEnergyVector g e (smoothPiece g e C κ hκ hc hκ0 hκ1 w k i)‖ ≤ R := by
  obtain ⟨B, hB, hpatch⟩ := exists_eventual_patch_energy_bound g e C κ hκ hc hκ0 hκ1 i
  let u := localInput g e C i w
  let L := ‖localization g e C i‖
  let T := (L ^ 2 + B) * ‖u‖ ^ 2
  have hT : 0 ≤ T := mul_nonneg (add_nonneg (sq_nonneg L) hB) (sq_nonneg ‖u‖)
  refine ⟨Real.sqrt T, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hpatch w hw] with k hk
  let f := smoothPiece g e C κ hκ hc hκ0 hκ1 w k i
  have hL : ‖smoothInclusion g e f‖ ≤ L * ‖u‖ := by
    rw [smoothPiece_inclusion]
    exact ((localization g e C i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left
        (mollifier_norm_le (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k u)
        (norm_nonneg _))
  have hLsq : ‖smoothInclusion g e f‖ ^ 2 ≤ L ^ 2 * ‖u‖ ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hL
  have hmass : (∫ p, (f : M → ℝ) p * (f : M → ℝ) p ∂normalizedChartVolume g e) =
      ‖smoothInclusion g e f‖ ^ 2 :=
    (inner_smoothInclusion g e f f).symm.trans (real_inner_self_eq_norm_sq _)
  have hsquare : ‖smoothEnergyVector g e f‖ ^ 2 ≤ T := by
    rw [smoothEnergyVector_norm_sq, hmass]
    change ‖smoothInclusion g e f‖ ^ 2 +
      (∫ p, gradientEnergy g (rawPiece g e C κ w k i) p ∂normalizedChartVolume g e) ≤ T
    dsimp only [T]
    change _ ≤ B * ‖u‖ ^ 2 at hk
    nlinarith only [hLsq, hk]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg T)).mp
  rwa [Real.sq_sqrt hT]

/-- Genuine finite norm_sum_le, not an assumed global energy estimate,
bounds the same actual smooth approximants in the unchanged energy norm. -/
theorem exists_eventual_total_energy_bound
    (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0) :
    ∃ R ≥ (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ‖smoothEnergyVector g e (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k)‖ ≤ R := by
  classical
  have hpiece (i : Fin C.count) :=
    exists_eventual_piece_energy_norm_bound g e C κ hκ hc hκ0 hκ1 w hw i
  let r : Fin C.count → ℝ := fun i => (hpiece i).choose
  have hr (i : Fin C.count) : 0 ≤ r i := (hpiece i).choose_spec.1
  have hall : ∀ᶠ k : ℕ in atTop, ∀ i : Fin C.count,
      ‖smoothEnergyVector g e (smoothPiece g e C κ hκ hc hκ0 hκ1 w k i)‖ ≤ r i :=
    Filter.eventually_all.mpr (fun i => (hpiece i).choose_spec.2)
  refine ⟨∑ i : Fin C.count, r i, Finset.sum_nonneg (fun i _ => hr i), ?_⟩
  filter_upwards [hall] with k hk
  rw [smoothApproximation_energyVector_eq_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hk i))

include C κ hκ hc hκ0 hκ1 in
/-- Actual finite-chart approximants and genuine weak energy closure construct
a true energy vector ABOVE THE SAME original annihilator w. -/
theorem exists_energyLift_of_shifted_annihilator
    (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0) :
    ∃ R ≥ (0 : ℝ), ∃ v : energyHilbert g e,
      ‖v‖ ≤ R ∧ energyInclusion g e v = w ∧
        ‖v‖ ^ 2 - ‖energyInclusion g e v‖ ^ 2 ≤ R ^ 2 := by
  obtain ⟨R, hR, hbound⟩ :=
    exists_eventual_total_energy_bound g e C κ hκ hc hκ0 hκ1 w hw
  let u : ℕ → energyHilbert g e := fun k =>
    (smoothEnergyVector g e (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k) :
      EnergyVector (actualOperator g e))
  have hb : ∀ᶠ k : ℕ in atTop, ‖u k‖ ≤ R := by
    simpa only [u, UniformSpace.Completion.norm_coe] using hbound
  have ht : Tendsto (fun k => energyInclusion g e (u k)) atTop (𝓝 w) := by
    simpa only [u, energyInclusion_on_smooth] using
      smoothApproximation_tendsto g e C κ hκ hc hκ0 hκ1 w
  have he : ∀ᶠ k : ℕ in atTop,
      ‖u k‖ ^ 2 - ‖energyInclusion g e (u k)‖ ^ 2 ≤ R ^ 2 := by
    filter_upwards [hb] with k hk
    have hs : ‖u k‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hk
    linarith [sq_nonneg ‖energyInclusion g e (u k)‖]
  obtain ⟨v, hv, hi, he'⟩ := exists_image_energy_le_of_bounded_approximation
    atTop (energyInclusion g e) u w R (R ^ 2) hb ht he
  exact ⟨R, hR, v, hv, hi, he'⟩

include C κ hκ hc hκ0 hκ1 in
/-- Actual completed-core duality and completion density force every genuine
shifted-smooth annihilator to zero; no connectedness/kernel profile is used. -/
theorem shifted_annihilator_eq_zero
    (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ f : scalarAlgebra (E := E) (M := M),
      inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0) :
    w = 0 := by
  obtain ⟨R, _hR, v, _hv, hI, _he⟩ :=
    exists_energyLift_of_shifted_annihilator g e C κ hκ hc hκ0 hκ1 w hw
  have htest (f : scalarAlgebra (E := E) (M := M)) :
      inner ℝ v ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) :
        energyHilbert g e) = 0 := by
    have hp := completed_inner_on_vector (actualOperator g e) v (smoothEnergyVector g e f)
    change inner ℝ v ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) :
      energyHilbert g e) = inner ℝ (energyInclusion g e v)
        (smoothInclusion g e f - laplacianOnL2Domain g e
          ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩) at hp
    rw [hI, laplacianOnL2Domain_apply] at hp
    exact hp.trans (hw f)
  have hcore (a : EnergyVector (actualOperator g e)) :
      inner ℝ v (a : energyHilbert g e) = 0 := by
    obtain ⟨f, rfl⟩ := smoothEnergyVector_surjective g e a
    exact htest f
  have hall (z : energyHilbert g e) : inner ℝ v z = 0 := by
    refine UniformSpace.Completion.induction_on z ?_ hcore
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hv0 : v = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (hall v)
  calc
    w = energyInclusion g e v := hI.symm
    _ = 0 := by rw [hv0, map_zero]

private def shiftedLinear : scalarAlgebra (E := E) (M := M) →ₗ[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) :=
  smoothInclusion g e - (smoothInclusion g e).comp (smoothLaplacian g)

include C κ hκ hc hκ0 hκ1 in
/-- Triviality of the DERIVED actual annihilator gives actual shifted-range
density via Hilbert orthogonality; no dense-range premise is supplied. -/
theorem shiftedSmooth_denseRange :
    DenseRange (RiemannianLaplacianGraphClosure.shiftedSmooth g e) := by
  let S := (shiftedLinear g e).range
  have horth : Sᗮ = ⊥ := by
    apply le_antisymm
    · intro w hw
      change w = 0
      apply shifted_annihilator_eq_zero g e C κ hκ hc hκ0 hκ1 w
      intro f
      exact (S.mem_orthogonal' w).mp hw (shiftedLinear g e f) ⟨f, rfl⟩
    · exact bot_le
  have htop : S.topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff (K := S)).mpr horth
  apply dense_iff_closure_eq.mpr
  change (S.topologicalClosure : Set (Lp ℝ 2 (normalizedChartVolume g e))) = Set.univ
  rw [htop]
  rfl

include C κ hκ hc hκ0 hκ1 in
/-- The actual smooth graph closure equals the actual resolvent graph now
that the formerly separate shifted-range density has been derived. -/
theorem closedGraph_mem_iff_resolvent_identity
    (z : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e)) :
    z ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) ↔
      RiemannianResolvent.metricResolvent g e (z.1 - z.2) = z.1 := by
  rw [RiemannianLaplacianGraphClosure.closedGraph_mem_iff]
  exact and_iff_left ((shiftedSmooth_denseRange g e C κ hκ hc hκ0 hκ1) (z.1 - z.2))

end NumStability.Geometry.Manifold.RiemannianAnnihilatorEnergyLift
