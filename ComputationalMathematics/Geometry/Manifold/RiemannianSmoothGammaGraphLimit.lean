import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothGammaDifference
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Actual Gamma-L2 limits of bounded smooth graph sequences

Ordinary Cauchy sequences of the SAME scalar and smooth-Laplacian L2
inclusions have bounded ranges in their original norms. The genuine smooth
Gamma graph estimate therefore gives a uniform bound on the individual Gamma
norms. The actual fourth-power Gamma-difference inequality, with that derived
bound, has a scalar pair-filter majorant tending to zero. This proves that the
actual Gamma classes are Cauchy. Completeness of the original Lp2 then gives
an actual limit. A final wrapper accepts ordinary strong graph-component limits.

No Gamma-Cauchy, Gamma-limit, nonlinear-chain, graph-density or spatial-regularity
conclusion is supplied as an input. The smooth sequence and its ordinary
uniform and graph-Cauchy bounds are explicit hypotheses; existence of such an
approximation for an arbitrary heat or energy vector is not asserted. Original E/tangent/Pi/Lp/energy
norms, every finite dimension including zero, and all actual Ricci signs are
retained. Limit independence under different graph approximations, identification
with a completed nonlinear Gamma, bounded graph approximant construction,
reciprocal/Fisher/LSI conclusions remain separate obligations.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianSmoothGammaGraphLimit

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open RiemannianVolumeGluing RiemannianVolumeMass FiniteModelUnitTangentCompactness
open RiemannianSmoothGammaGraphControl RiemannianSmoothGammaDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

/-- Bounded original graph components and the actual smooth fourth-moment
estimate give one genuine bound before choosing the sequence index. -/
theorem exists_gammaClass_uniform_norm_bound
    (f : ℕ → scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hfR : ∀ k p, |(f k : M → ℝ) p| ≤ R)
    (hI : CauchySeq (fun k => smoothInclusion g e (f k)))
    (hL : CauchySeq (fun k => smoothInclusion g e (smoothLaplacian g (f k)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖gammaClass g e (f k)‖ ≤ B := by
  obtain ⟨A₀, hA₀⟩ := hI.isBounded_range.exists_norm_le
  obtain ⟨D₀, hD₀⟩ := hL.isBounded_range.exists_norm_le
  let A : ℝ := 1 + |A₀|
  let D : ℝ := 1 + |D₀|
  have hA : 0 ≤ A := by dsimp only [A]; linarith [abs_nonneg A₀]
  have hD : 0 ≤ D := by dsimp only [D]; linarith [abs_nonneg D₀]
  have hIA (k : ℕ) : ‖smoothInclusion g e (f k)‖ ≤ A := by
    have hk := hA₀ _ (mem_range_self k)
    have hA₀A : A₀ ≤ A := by dsimp only [A]; linarith [le_abs_self A₀]
    exact hk.trans hA₀A
  have hLD (k : ℕ) : ‖smoothInclusion g e (smoothLaplacian g (f k))‖ ≤ D := by
    have hk := hD₀ _ (mem_range_self k)
    have hD₀D : D₀ ≤ D := by dsimp only [D]; linarith [le_abs_self D₀]
    exact hk.trans hD₀D
  let C : ℝ := 2 * |completedRicciLowerConstant g|
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (abs_nonneg _)
  let P : ℝ := R ^ 2 * (11 * D ^ 2 + C * (A * D))
  have hP : 0 ≤ P :=
    mul_nonneg (sq_nonneg R)
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg D))
        (mul_nonneg hC (mul_nonneg hA hD)))
  have hPbound (k : ℕ) : ‖gammaClass g e (f k)‖ ^ 2 ≤ P := by
    have hsq : ‖smoothInclusion g e (smoothLaplacian g (f k))‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hLD k) 2
    have hprod : ‖smoothInclusion g e (f k)‖ *
        ‖smoothInclusion g e (smoothLaplacian g (f k))‖ ≤ A * D :=
      mul_le_mul (hIA k) (hLD k) (norm_nonneg _) hA
    have hb := gammaClass_norm_sq_le_graph g e (f k) R (hfR k)
    apply hb.trans
    change R ^ 2 * (11 * ‖smoothInclusion g e (smoothLaplacian g (f k))‖ ^ 2 +
      C * (‖smoothInclusion g e (f k)‖ *
        ‖smoothInclusion g e (smoothLaplacian g (f k))‖)) ≤ P
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
        (mul_le_mul_of_nonneg_left hprod hC)) (sq_nonneg R)
  refine ⟨1 + P, by linarith only [hP], fun k => ?_⟩
  have hB : 0 ≤ 1 + P := by linarith only [hP]
  have hPB : P ≤ (1 + P) ^ 2 := by nlinarith only [hP, sq_nonneg P]
  exact (sq_le_sq₀ (norm_nonneg _) hB).mp ((hPbound k).trans hPB)

/-- The genuine pair-filter fourth-power bound proves CauchySeq of the actual
Gamma classes from the two ordinary graph-component Cauchy hypotheses. -/
theorem gammaClass_cauchySeq_of_graph_cauchy
    (f : ℕ → scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hfR : ∀ k p, |(f k : M → ℝ) p| ≤ R)
    (hI : CauchySeq (fun k => smoothInclusion g e (f k)))
    (hL : CauchySeq (fun k => smoothInclusion g e (smoothLaplacian g (f k)))) :
    CauchySeq (fun k => gammaClass g e (f k)) := by
  obtain ⟨B, _hB, hb⟩ := exists_gammaClass_uniform_norm_bound g e f R hfR hI hL
  let DI : ℕ × ℕ → ℝ := fun p =>
    ‖smoothInclusion g e (f p.1) - smoothInclusion g e (f p.2)‖
  let DL : ℕ × ℕ → ℝ := fun p =>
    ‖smoothInclusion g e (smoothLaplacian g (f p.1)) -
      smoothInclusion g e (smoothLaplacian g (f p.2))‖
  have hDI : Tendsto DI atTop (𝓝 0) := by
    simpa only [DI, dist_eq_norm] using
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hI)
  have hDL : Tendsto DL atTop (𝓝 0) := by
    simpa only [DL, dist_eq_norm] using
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hL)
  let C : ℝ := 2 * |completedRicciLowerConstant g|
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (abs_nonneg _)
  let Q : ℕ × ℕ → ℝ := fun p =>
    4 * ((2 * R) ^ 2 * (11 * (DL p) ^ 2 + C * (DI p * DL p))) * (2 * B) ^ 2
  have hpoly : Tendsto (fun p => 11 * (DL p) ^ 2 + C * (DI p * DL p))
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] using
      (((hDL.pow 2).const_mul (11 : ℝ)).add ((hDI.mul hDL).const_mul C))
  have hQ : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q, mul_zero, zero_mul] using
      (((hpoly.const_mul ((2 * R) ^ 2)).const_mul (4 : ℝ)).mul_const ((2 * B) ^ 2))
  have hfourth (p : ℕ × ℕ) :
      ‖gammaClass g e (f p.1) - gammaClass g e (f p.2)‖ ^ 4 ≤ Q p := by
    have hraw := gammaClass_sub_norm_fourth_le_graph g e (f p.1) (f p.2) R
      (hfR p.1) (hfR p.2)
    have hsum : ‖gammaClass g e (f p.1)‖ + ‖gammaClass g e (f p.2)‖ ≤ 2 * B := by
      linarith only [hb p.1, hb p.2]
    have hsqsum : (‖gammaClass g e (f p.1)‖ + ‖gammaClass g e (f p.2)‖) ^ 2 ≤
        (2 * B) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum 2
    have hDI0 : 0 ≤ DI p := norm_nonneg _
    have hDL0 : 0 ≤ DL p := norm_nonneg _
    have hbase : 0 ≤ 4 * ((2 * R) ^ 2 * (11 * (DL p) ^ 2 + C * (DI p * DL p))) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
        (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg hC (mul_nonneg hDI0 hDL0))))
    change ‖gammaClass g e (f p.1) - gammaClass g e (f p.2)‖ ^ 4 ≤
      4 * ((2 * R) ^ 2 * (11 * (DL p) ^ 2 + C * (DI p * DL p))) *
        (‖gammaClass g e (f p.1)‖ + ‖gammaClass g e (f p.2)‖) ^ 2 at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left hsqsum hbase)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall (fun p => ha.trans_le (dist_nonneg :
      0 ≤ dist (gammaClass g e (f p.1)) (gammaClass g e (f p.2))))
  · intro ε hε
    have hε4 : (0 : ℝ) < ε ^ 4 := pow_pos hε 4
    have hsmall : ∀ᶠ p in (atTop : Filter (ℕ × ℕ)), Q p < ε ^ 4 :=
      Filter.Tendsto.eventually_lt_const hε4 hQ
    filter_upwards [hsmall] with p hp
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 4 hε.le ((hfourth p).trans_lt hp)

/-- Completeness gives an actual original-Lp2 vector limit of the constructed
Gamma sequence. No Gamma-limit or nonlinear closure conclusion is assumed. -/
theorem exists_gammaClass_limit_of_graph_cauchy
    (f : ℕ → scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hfR : ∀ k p, |(f k : M → ℝ) p| ≤ R)
    (hI : CauchySeq (fun k => smoothInclusion g e (f k)))
    (hL : CauchySeq (fun k => smoothInclusion g e (smoothLaplacian g (f k)))) :
    ∃ G : Lp ℝ 2 (normalizedChartVolume g e),
      Tendsto (fun k => gammaClass g e (f k)) atTop (𝓝 G) :=
  cauchySeq_tendsto_of_complete
    (gammaClass_cauchySeq_of_graph_cauchy g e f R hfR hI hL)

/-- The same actual Gamma-L2 limit follows from ordinary strong convergence
of the two original graph components. No spatial smoothness of a limit is assumed. -/
theorem exists_gammaClass_limit_of_graph_tendsto
    (f : ℕ → scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hfR : ∀ k p, |(f k : M → ℝ) p| ≤ R)
    (u v : Lp ℝ 2 (normalizedChartVolume g e))
    (hI : Tendsto (fun k => smoothInclusion g e (f k)) atTop (𝓝 u))
    (hL : Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (f k))) atTop (𝓝 v)) :
    ∃ G : Lp ℝ 2 (normalizedChartVolume g e),
      Tendsto (fun k => gammaClass g e (f k)) atTop (𝓝 G) :=
  exists_gammaClass_limit_of_graph_cauchy g e f R hfR hI.cauchySeq hL.cauchySeq

end NumStability.Geometry.Manifold.RiemannianSmoothGammaGraphLimit
