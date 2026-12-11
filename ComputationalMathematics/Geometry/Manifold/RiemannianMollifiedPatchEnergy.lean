import ComputationalMathematics.Geometry.Manifold.RiemannianFiniteChartMollification
import ComputationalMathematics.Geometry.Manifold.RiemannianChartGradientEnergy
import ComputationalMathematics.Analysis.Geometry.CoordinateCutoffProductEnergy
import ComputationalMathematics.Analysis.PartialDifferentialEquations.CoordinateMollifiedCutoffEnergy

/-!
# Uniform intrinsic energy bounds for actual mollified partition pieces

Every patch uses the same fixed outer Haar-L2 input constructed from the
original normalized-volume input before the sequence index varies. Actual
inverse-chart identities and open-target derivative germs identify the literal
coordinate formula with cutoff times convolution. Partition support lies inside
the energy-controlled compact ball. Intrinsic chart-energy comparison, compact
cutoff-product estimates, the fixed-input mollified cutoff estimate and genuine
Young contraction derive one nonnegative constant before the annihilator input.

The only equation premise is the original global shifted-smooth annihilator.
Ordinary smooth compact nonnegative unit-mass kernel data are explicit; no local
PDE, H1, coercivity, energy, approximation or comparison profile is supplied.
Original finite norms, finite dimension zero and nonorientable geometry remain.
Finite completed-energy summation and weak-energy closure are separate steps.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal
namespace NumStability.Geometry.Manifold.RiemannianMollifiedPatchEnergy

open FiniteEllipticChartPartition RiemannianFiniteChartMollification
open RiemannianChartGradientEnergy BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianVolumeMass RiemannianVolumeGluing SmoothScalarDensity
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open NumStability.Analysis.Geometry.CoordinateKoszul
open NumStability.Analysis.Geometry.CoordinateMetricGradient
open NumStability.Analysis.Geometry.CoordinateCutoffProductEnergy
open NumStability.Analysis.PartialDifferentialEquations.HaarMollificationL2
open NumStability.Analysis.PartialDifferentialEquations.CoordinateMollifiedCutoffEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E) (C : EllipticChartCover (M := M) e)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev haar : Measure (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).addHaar

/-- The literal smooth right-convolution of the already fixed outer input. -/
def coordinateMollification (κ : (Fin n → ℝ) → ℝ)
    (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) (i : Fin C.count) (z : Fin n → ℝ) : ℝ :=
  ∫ y, localInput g e C i w y * kernel κ k (z - y) ∂haar

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the TRUE chart target has the literal cutoff-product
coordinate formula. No raw inverse-chart identity is used outside the target. -/
theorem rawPiece_coordinate_eq (κ : (Fin n → ℝ) → ℝ)
    (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) (i : Fin C.count)
    (z : Fin n → ℝ) (hz : z ∈ basisChartTarget e (C.center i)) :
    basisCoordinateFunction e (C.center i) (rawPiece g e C κ w k i) z =
      coordinateCutoff e C i z * coordinateMollification g e C κ w k i z := by
  have hcoord : e.equivFunL ((chartAt E (C.center i))
      (basisInverseChart e (C.center i) z)) = z := by
    change e.equivFunL ((chartAt E (C.center i))
      ((chartAt E (C.center i)).symm (e.equivFunL.symm z))) = z
    rw [(chartAt E (C.center i)).right_inv hz, e.equivFunL.apply_symm_apply]
  change partition e C i (basisInverseChart e (C.center i) z) *
      coordinateMollification g e C κ w k i
        (e.equivFunL ((chartAt E (C.center i)) (basisInverseChart e (C.center i) z))) = _
  rw [hcoord]
  rw [coordinateCutoff, indicator_of_mem hz]

set_option backward.isDefEq.respectTransparency false in
/-- The actual open-target equality gives ordinary derivative agreement,
including every original finite coordinate direction. -/
theorem rawPiece_coordinate_differential_eq (κ : (Fin n → ℝ) → ℝ)
    (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) (i : Fin C.count)
    (z : Fin n → ℝ) (hz : z ∈ basisChartTarget e (C.center i)) :
    differentialCoordinates (basisCoordinateFunction e (C.center i) (rawPiece g e C κ w k i)) z =
      differentialCoordinates (fun y => coordinateCutoff e C i y *
        coordinateMollification g e C κ w k i y) z := by
  have he : basisCoordinateFunction e (C.center i) (rawPiece g e C κ w k i) =ᶠ[𝓝 z]
      (fun y => coordinateCutoff e C i y * coordinateMollification g e C κ w k i y) := by
    filter_upwards [(basisChartTarget_isOpen e (C.center i)).mem_nhds hz] with y hy
    exact rawPiece_coordinate_eq g e C κ w k i y hy
  ext j
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) he.fderiv_eq

private theorem rawPiece_support (κ : (Fin n → ℝ) → ℝ)
    (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) (i : Fin C.count) :
    tsupport (rawPiece g e C κ w k i) ⊆ tsupport (partition e C i) :=
  tsupport_mul_subset_left

variable (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ)
  (hc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
  (hκ1 : (∫ z, κ z ∂haar) = 1)

include hκ hc hκ0 hκ1 in
omit [T2Space M] in
private theorem coordinateMollification_sq_le (w : Lp ℝ 2 (normalizedChartVolume g e))
    (k : ℕ) (i : Fin C.count) (K : Set (Fin n → ℝ)) :
    (∫ z in K, coordinateMollification g e C κ w k i z ^ 2 ∂haar) ≤
      ‖localInput g e C i w‖ ^ 2 := by
  let u := localInput g e C i w
  let J := mollifier haar κ hκ hc hκ0 hκ1 k u
  have he : (J : (Fin n → ℝ) → ℝ) =ᵐ[haar] coordinateMollification g e C κ w k i :=
    mollifier_ae haar κ hκ hc hκ0 hκ1 k u
  have hi : Integrable (fun z => coordinateMollification g e C κ w k i z ^ 2) haar :=
    (Lp.memLp J).integrable_sq.congr (he.mono fun z hz => congrArg (fun r : ℝ => r ^ 2) hz)
  have hn : (∫ z, coordinateMollification g e C κ w k i z ^ 2 ∂haar) = ‖J‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    change coordinateMollification g e C κ w k i z ^ 2 = J z * J z
    rw [hz]
    ring
  calc
    _ ≤ ∫ z, coordinateMollification g e C κ w k i z ^ 2 ∂haar :=
      setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
    _ = ‖J‖ ^ 2 := hn
    _ ≤ ‖u‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (mollifier_norm_le haar κ hκ hc hκ0 hκ1 k u)

include hκ hc hκ0 hκ1 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual uniform intrinsic per-patch gradient energy. The constant is
chosen before w; the ONLY weak-equation hypothesis is the original global
shifted annihilator identity. Every estimate and support condition is derived
from the actual chosen chart/partition/mollifier construction. -/
theorem exists_eventual_patch_energy_bound (i : Fin C.count) :
    ∃ B ≥ (0 : ℝ), ∀ w : Lp ℝ 2 (normalizedChartVolume g e),
      (∀ f : scalarAlgebra (E := E) (M := M),
        inner ℝ w (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) = 0) →
      ∀ᶠ k : ℕ in atTop,
        (∫ p, gradientEnergy g (rawPiece g e C κ w k i) p ∂normalizedChartVolume g e) ≤
          B * ‖localInput g e C i w‖ ^ 2 := by
  let a := C.center i
  let p₀ := basisPoint e a
  let r := C.radius i
  let K := Metric.closedBall p₀ (r / 4)
  let σ := coordinateCutoff e C i
  have hr : 0 < r := C.radius_pos i
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKT : K ⊆ basisChartTarget e a :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans (C.outer_subset i)
  obtain ⟨Cg, hCg, hgradient⟩ := exists_chart_gradient_energy_bound g e a K hK hKT
  have hσ : ContDiff ℝ ∞ σ := (coordinateCutoff_contDiff_compact e C i).1
  obtain ⟨A, hA, hproduct⟩ := exists_compact_cutoff_product_energy_bound haar K hK σ hσ
  obtain ⟨δ₀, Ce, hδ₀, hCe, hcutoff⟩ := actual_chart_cutoff_energy_bound g e a p₀ r hr
    (C.outer_subset i) κ hκ hc hκ0 hκ1
  refine ⟨Cg * A * (Ce + 1), mul_nonneg (mul_nonneg hCg hA) (by linarith), fun w hw => ?_⟩
  have hsmall : ∀ᶠ k : ℕ in atTop, scale k < δ₀ :=
    (tendsto_order.mp scale_tendsto_zero).2 δ₀ hδ₀
  filter_upwards [hsmall] with k hk
  let v := coordinateMollification g e C κ w k i
  let F := rawPiece g e C κ w k i
  have hv : ContDiff ℝ ∞ v :=
    (mollifier_smooth_representative haar κ hκ hc hκ0 hκ1 k (localInput g e C i w)).1
  have hF : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ F := rawPiece_contMDiff g e C κ hκ hc hκ0 hκ1 w k i
  have hs : tsupport F ⊆ (chartAt E a).source :=
    (rawPiece_support g e C κ w k i).trans (fun _ hp => (partition_subordinate e C i hp).1)
  have hcK : ∀ p ∈ tsupport F, e.equivFunL ((chartAt E a) p) ∈ K := by
    intro p hp
    have hinner := (partition_subordinate e C i (rawPiece_support g e C κ w k i hp)).2
    exact (Metric.closedBall_subset_closedBall (show r / 16 ≤ r / 4 by linarith))
      (Metric.ball_subset_closedBall hinner)
  have hbase := hcutoff w hw (scale k) (scale_pos k) hk
  change IntegrableOn (fun z => ‖differentialCoordinates v z‖ ^ 2) K haar ∧
    (∫ z in K, ‖differentialCoordinates v z‖ ^ 2 ∂haar) ≤
      Ce * ‖localInput g e C i w‖ ^ 2 at hbase
  have hsum : (∫ z in K, ‖differentialCoordinates v z‖ ^ 2 ∂haar) +
      (∫ z in K, v z ^ 2 ∂haar) ≤ (Ce + 1) * ‖localInput g e C i w‖ ^ 2 := by
    have hv0 := coordinateMollification_sq_le g e C κ hκ hc hκ0 hκ1 w k i K
    linarith [hbase.2]
  have heq : (∫ z in K, ‖differentialCoordinates (basisCoordinateFunction e a F) z‖ ^ 2 ∂haar) =
      ∫ z in K, ‖differentialCoordinates (fun y => σ y * v y) z‖ ^ 2 ∂haar := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [rawPiece_coordinate_differential_eq g e C κ w k i z (hKT hz)]
  calc
    _ ≤ Cg * ∫ z in K, ‖differentialCoordinates (basisCoordinateFunction e a F) z‖ ^ 2 ∂haar :=
      hgradient F hF hs hcK
    _ = Cg * ∫ z in K, ‖differentialCoordinates (fun y => σ y * v y) z‖ ^ 2 ∂haar :=
      congrArg (fun s : ℝ => Cg * s) heq
    _ ≤ Cg * (A * ((∫ z in K, ‖differentialCoordinates v z‖ ^ 2 ∂haar) + ∫ z in K, v z ^ 2 ∂haar)) :=
      mul_le_mul_of_nonneg_left (hproduct v hv).2 hCg
    _ ≤ Cg * (A * ((Ce + 1) * ‖localInput g e C i w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hA) hCg
    _ = _ := by ring

end NumStability.Geometry.Manifold.RiemannianMollifiedPatchEnergy
