import ComputationalMathematics.Geometry.Manifold.ChartDistancePathControl
import ComputationalMathematics.Geometry.Manifold.BasisChartDifferentialTransport
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.NormNum

/-!
# Actual local canonical-metric Lipschitz inverse charts

The literal fixed real matrix pairing is converted into an
actual continuous bilinear map using only the standard finite-dimensional
Pi structures. Its actual operator norm bounds the square-root quadratic
expression in the ORIGINAL Pi norm. The actual supplied metric's uniform
frozen-Gram comparison and the already proved genuine straight-chart path
bound then give a canonical-metric Lipschitz constant on an actual small
convex coordinate ball, for EVERY pair of points in that ball.
No inverse-chart Lipschitz, distance comparison or geodesic profile is a
premise of the final theorem. No original model/tangent norm or atlas is
changed. Constants may be zero, and empty finite bases are included. This is
an auxiliary local Lipschitz producer, not energy minimality or a smooth
minimizing-geodesic theorem.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle
open scoped Topology Manifold ContDiff ENNReal NNReal Matrix BigOperators
namespace NumStability.Geometry.Manifold.RiemannianInverseChartLipschitz

open NumStability.Analysis.Geometry.CompactMetricEllipsoids
open FrozenMetricGramComparison BasisChartCoordinates BasisChartDifferentialTransport
open ChartDistancePathControl CanonicalRiemannianDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal actual matrix bilinear pairing, made continuous by the
existing finite-dimensional Pi structure, without installing a new norm. -/
def matrixBilinCLM (A : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  (((LinearMap.toContinuousLinearMap :
    ((ι → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((ι → ℝ) →L[ℝ] ℝ)).toLinearMap.comp
      A.toBilin').toContinuousLinearMap)

/-- Its value is the actual original matrix expression. -/
theorem matrixBilinCLM_apply (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    matrixBilinCLM A u v = u ⬝ᵥ (A *ᵥ v) := by
  change A.toBilin' u v = u ⬝ᵥ (A *ᵥ v)
  exact Matrix.toBilin'_apply' A u v

/-- The actual fixed operator norm bounds the literal quadratic square root
in the original Pi norm. This even holds for arbitrary real matrices. -/
theorem sqrt_quadratic_le_originalNorm (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    Real.sqrt (v ⬝ᵥ (A *ᵥ v)) ≤ Real.sqrt ‖matrixBilinCLM A‖ * ‖v‖ := by
  have hquad : v ⬝ᵥ (A *ᵥ v) ≤ ‖matrixBilinCLM A‖ * ‖v‖ ^ 2 := by
    calc
      _ ≤ |v ⬝ᵥ (A *ᵥ v)| := le_abs_self _
      _ ≤ ‖matrixBilinCLM A‖ * ‖v‖ ^ 2 := by
        simpa only [matrixBilinCLM_apply, Real.norm_eq_abs, pow_two, mul_assoc] using
          (matrixBilinCLM A).le_opNorm₂ v v
  calc
    _ ≤ Real.sqrt (‖matrixBilinCLM A‖ * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hquad
    _ = _ := by
      rw [Real.sqrt_mul (matrixBilinCLM A).opNorm_nonneg, Real.sqrt_sq (norm_nonneg v)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth positive metric data produce a genuine coordinate ball and
an actual canonical-metric Lipschitz inverse chart on that whole ball. There
is no supplied Lipschitz/comparison profile and no compactness restriction. -/
theorem exists_lipschitzOn_basisInverseChart (e : Module.Basis ι ℝ E) (a : M)
    (x : ι → ℝ) (hx : x ∈ basisChartTarget e a) :
    letI : MetricSpace M := canonicalMetricSpace g
    ∃ r > (0 : ℝ), Metric.ball x r ⊆ basisChartTarget e a ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (basisInverseChart e a) (Metric.ball x r) := by
  let : MetricSpace M := canonicalMetricSpace g
  obtain ⟨U, hU, hxU, hUS, hcomp⟩ :=
    exists_basisMetric_open_comparison g e a x hx (1 / 2) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let G := basisCoordinateMetric g e a
  let B := matrixBilinCLM (G x)
  let C : ℝ := (9 / 2 : ℝ) * Real.sqrt ‖B‖
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  let K : ℝ≥0 := ⟨C, hC⟩
  have hcmp (z : ι → ℝ) (hz : z ∈ Metric.ball x r) (v : ι → ℝ) :
      (1 / 2 : ℝ) * gramNorm G x v ≤ gramNorm G z v ∧
        gramNorm G z v ≤ (3 / 2 : ℝ) * gramNorm G x v := by
    have h := hcomp z (hball hz) v
    norm_num at h
    exact h
  refine ⟨r, hr, hball.trans hUS, K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have hrelative (w : ι → ℝ) (hw : w ∈ Metric.ball x r) (v : ι → ℝ) :
      gramNorm G w v ≤ (3 : ℝ) * gramNorm G y v := by
    have hupper := (hcmp w hw v).2
    have hlower := (hcmp y hy v).1
    linarith
  have he := canonicalEDist_chartLine_le g e a (Metric.ball x r) (convex_ball x r)
    (hball.trans hUS) y z hy hz 3 hrelative
  have hsize : (3 : ℝ) * gramNorm G y (z - y) ≤ C * ‖z - y‖ := by
    have hcenter := (hcmp y hy (z - y)).2
    have hfixed : gramNorm G x (z - y) ≤ Real.sqrt ‖B‖ * ‖z - y‖ :=
      sqrt_quadratic_le_originalNorm (G x) (z - y)
    calc
      _ ≤ (9 / 2 : ℝ) * gramNorm G x (z - y) := by linarith
      _ ≤ (9 / 2 : ℝ) * (Real.sqrt ‖B‖ * ‖z - y‖) :=
        mul_le_mul_of_nonneg_left hfixed (by norm_num)
      _ = C * ‖z - y‖ := by dsimp only [C]; ring
  have hdist : dist (basisInverseChart e a y) (basisInverseChart e a z) ≤ C * ‖z - y‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg _))).mp
    rw [← edist_dist, canonicalMetricSpace_edist]
    exact he.trans (ENNReal.ofReal_le_ofReal hsize)
  simpa only [K, NNReal.coe_mk, dist_eq_norm, norm_sub_rev] using! hdist

end NumStability.Geometry.Manifold.RiemannianInverseChartLipschitz
