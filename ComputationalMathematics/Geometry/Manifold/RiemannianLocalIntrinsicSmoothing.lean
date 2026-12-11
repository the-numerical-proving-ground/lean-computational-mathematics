import ComputationalMathematics.Geometry.Manifold.RiemannianFrozenChartLipschitzControl
import ComputationalMathematics.Geometry.Manifold.BoundedContinuousChartExtension
import ComputationalMathematics.Analysis.Calculus.PositiveConvolutionDirectionalControl

/-!
# Actual local smoothing of every original intrinsic Lipschitz observable

Genuine frozen-metric chart balls, the actual bounded
measurable chart extension and a literal normalized compact bump construct
smooth coordinate approximants. Their value error is arbitrarily small on the
smaller closed chart ball, and their actual derivative has universal factor 9
relative to the moving actual metric. No approximation or derivative profile
is supplied. The original manifold, coordinate norms and atlas are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory MeasureTheory.Measure
open scoped Topology Manifold ContDiff NNReal ENNReal Matrix
namespace NumStability.Geometry.Manifold.RiemannianLocalIntrinsicSmoothing

open RiemannianFrozenChartLipschitzControl BoundedContinuousChartExtension
open FrozenMetricGramComparison BasisChartCoordinates BasisChartDifferentialTransport
open CanonicalRiemannianDistance RiemannianInverseChartLipschitz
open NumStability.Analysis.Geometry.MatrixQuadraticSeminorm
open NumStability.Analysis.Calculus.LipschitzPositiveConvolution
open NumStability.Analysis.Calculus.PositiveConvolutionDirectionalControl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  {ι : Type*} [Fintype ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p))

/-- Actual compact positive convolution constructs smooth local approximants
for every original intrinsic K-Lipschitz observable. The derivative factor 9
is universal; the value error is arbitrary, including K=0 and empty bases. -/
theorem exists_local_intrinsic_smoothing (e : Module.Basis ι ℝ E) (a : M)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a)
    (μ : Measure (ι → ℝ)) [IsAddHaarMeasure μ]
    (f : C(M,ℝ)) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K (f : M → ℝ)) :
    ∃ r > (0 : ℝ), Metric.ball x (2*r) ⊆ basisChartTarget e a ∧
      ∀ ε > (0 : ℝ), ∃ F : (ι → ℝ) → ℝ, ContDiff ℝ ∞ F ∧
        (∀ y ∈ Metric.closedBall x r, |F y-f (basisInverseChart e a y)| < ε) ∧
        (∀ y ∈ Metric.closedBall x r, ∀ v : ι → ℝ,
          |fderiv ℝ F y v| ≤ (9*(K : ℝ))*gramNorm (basisCoordinateMetric g e a) y v) := by
  classical
  let G := basisCoordinateMetric g e a
  let q := quadraticSeminorm (G x) ((basisCoordinateMetric_posDef g e a x hx).posSemidef)
  let c : ℝ := (9/2 : ℝ)*(K : ℝ)
  have hc : 0 ≤ c := mul_nonneg (by norm_num) K.coe_nonneg
  obtain ⟨r₁, hr₁, hT₁, hinc⟩ := exists_intrinsic_frozenChart_lipschitz g e a x hx f K hLip
  obtain ⟨U, hU, hxU, hUT, hcomp⟩ :=
    exists_basisMetric_open_comparison g e a x hx (1/2) (by norm_num)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let r : ℝ := min r₁ r₂/4
  have hr : 0 < r := div_pos (lt_min hr₁ hr₂) (by norm_num)
  have hsub₁ : Metric.ball x (2*r) ⊆ Metric.ball x r₁ :=
    Metric.ball_subset_ball (by dsimp only [r]; have h := min_le_left r₁ r₂; linarith)
  have hsub₂ : Metric.ball x (2*r) ⊆ Metric.ball x r₂ :=
    Metric.ball_subset_ball (by dsimp only [r]; have h := min_le_right r₁ r₂; linarith)
  have hT : Metric.ball x (2*r) ⊆ basisChartTarget e a := hsub₁.trans hT₁
  have hsmall (y : ι → ℝ) (hy : y ∈ Metric.closedBall x r) : y ∈ Metric.ball x (2*r) := by
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
  have hquad (v : ι → ℝ) : q v ≤ Real.sqrt ‖matrixBilinCLM (G x)‖*‖v‖ :=
    sqrt_quadratic_le_originalNorm (G x) v
  let B : ℝ := c*Real.sqrt ‖matrixBilinCLM (G x)‖
  have hB : 0 ≤ B := mul_nonneg hc (Real.sqrt_nonneg _)
  let w := zeroExtendedCoordinates e a f
  have hw : LocallyIntegrable w μ := zeroExtendedCoordinates_locallyIntegrable e a f μ
  let p : Seminorm ℝ (ι → ℝ) := q.comp (c • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
  have hp (y : ι → ℝ) : p y = c*q y := by
    change q (c • y) = c*q y
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hlocal : ∀ u ∈ Metric.ball x (2*r), ∀ v ∈ Metric.ball x (2*r),
      |w u-w v| ≤ p (u-v) := by
    intro u hu v hv
    rw [show w u = f (basisInverseChart e a u) from zeroExtendedCoordinates_eq e a f u (hT hu),
      show w v = f (basisInverseChart e a v) from zeroExtendedCoordinates_eq e a f v (hT hv), hp,
      abs_sub_comm]
    exact hinc v (hsub₁ hv) u (hsub₁ hu)
  refine ⟨r, hr, hT, ?_⟩
  intro ε hε
  let δ : ℝ := min (r/2) (ε/(2*(B+1)))
  have hδ : 0 < δ := lt_min (half_pos hr) (div_pos hε (by positivity))
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδB : B*δ < ε := by
    have hden : 0 < 2*(B+1) := by positivity
    have hle : (B+1)*δ ≤ (B+1)*(ε/(2*(B+1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have he : (B+1)*(ε/(2*(B+1))) = ε/2 := by field_simp
    have hb : B*δ ≤ (B+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  let b : ContDiffBump (0 : ι → ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let ρ := b.normed μ
  have hρs : tsupport ρ ⊆ Metric.closedBall (0 : ι → ℝ) δ := by
    change tsupport (b.normed μ) ⊆ Metric.closedBall (0 : ι → ℝ) b.rOut
    rw [b.tsupport_normed_eq]
  have hwindow (y : ι → ℝ) (hy : y ∈ Metric.closedBall x r) (z : ι → ℝ)
      (hz : z ∈ tsupport ρ) : y-z ∈ Metric.ball x (2*r) := by
    have hyN : ‖y-x‖ ≤ r := Metric.mem_closedBall.mp hy
    have hzN : ‖z‖ ≤ δ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hρs hz
    change dist (y-z) x < 2*r
    calc
      _ = ‖(y-x)-z‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖y-x‖+‖z‖ := norm_sub_le _ _
      _ ≤ r+δ := add_le_add hyN hzN
      _ < 2*r := by linarith
  let F := positiveConvolution μ ρ w
  refine ⟨F, positiveConvolution_contDiff μ ρ b.contDiff_normed b.hasCompactSupport_normed w hw,
    ?_, ?_⟩
  · intro y hy
    have herr : |F y-f (basisInverseChart e a y)| ≤ B*δ := by
      have h := positiveConvolution_difference_le μ ρ b.contDiff_normed b.hasCompactSupport_normed
        b.nonneg_normed b.integral_normed w (fun _ => f (basisInverseChart e a y))
        hw continuous_const.locallyIntegrable y y (B*δ) (by
          intro z hz
          have hzS := subset_tsupport ρ hz
          have hwval := zeroExtendedCoordinates_eq e a f (y-z) (hT (hwindow y hy z hzS))
          change |w (y-z)-f (basisInverseChart e a y)| ≤ _
          rw [show w (y-z) = f (basisInverseChart e a (y-z)) from hwval]
          have hi := hinc (y-z) (hsub₁ (hwindow y hy z hzS)) y (hsub₁ (hsmall y hy))
          rw [show y-(y-z) = z by abel] at hi
          have hzN : ‖z‖ ≤ δ := by
            simpa only [Metric.mem_closedBall, dist_zero_right] using hρs hzS
          calc
            _ ≤ c*q z := hi
            _ ≤ c*(Real.sqrt ‖matrixBilinCLM (G x)‖*‖z‖) :=
              mul_le_mul_of_nonneg_left (hquad z) hc
            _ = B*‖z‖ := by dsimp only [B]; ring
            _ ≤ B*δ := mul_le_mul_of_nonneg_left hzN hB)
      have he : positiveConvolution μ ρ (fun _ => f (basisInverseChart e a y)) y =
          f (basisInverseChart e a y) := by
        change (∫ z, ρ z*f (basisInverseChart e a y) ∂μ) = _
        rw [integral_mul_const, b.integral_normed, one_mul]
      rw [he] at h
      exact h
    exact herr.trans_lt hδB
  · intro y hy v
    have hD := fderiv_positiveConvolution_le_seminorm μ ρ b.contDiff_normed
      b.hasCompactSupport_normed b.nonneg_normed b.integral_normed w hw p
        (Metric.ball x (2*r)) Metric.isOpen_ball hlocal y v (hwindow y hy)
    rw [hp] at hD
    have hlow : (1/2 : ℝ)*q v ≤ gramNorm G y v := by
      have h := (hcomp y (hball₂ (hsub₂ (hsmall y hy))) v).1
      norm_num at h
      exact h
    have hq : q v ≤ 2*gramNorm G y v := by linarith
    exact hD.trans ((mul_le_mul_of_nonneg_left hq hc).trans_eq (by dsimp only [c]; ring))

end NumStability.Geometry.Manifold.RiemannianLocalIntrinsicSmoothing
