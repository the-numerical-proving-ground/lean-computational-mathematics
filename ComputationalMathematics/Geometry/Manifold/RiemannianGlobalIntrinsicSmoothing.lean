import ComputationalMathematics.Geometry.Manifold.RiemannianIntrinsicSmoothingCover
import ComputationalMathematics.Geometry.Manifold.BasisChartScalarPullback
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothPartitionGluing
import ComputationalMathematics.Geometry.Manifold.SmoothScalarDensity

/-!
# Constructed global smooth approximation of original intrinsic Lipschitz functions

Actual local convolution, an actual finite chart cover
and the actual subordinate smooth partition construct global smooth scalars.
Their uniform value error is arbitrary, and their actual metric differential
bound is 9K+epsilon. All chart-dependent partition constants affect only the
internally chosen value-error scales. No approximation, derivative or metric
comparison profile is supplied. Original model, topology and atlas are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory MeasureTheory.Measure
open scoped Topology Manifold ContDiff NNReal Matrix
namespace NumStability.Geometry.Manifold.RiemannianGlobalIntrinsicSmoothing

open RiemannianIntrinsicSmoothingCover FiniteEllipticChartPartition
open BasisChartScalarPullback SmoothPartitionScalarDifferential RiemannianSmoothPartitionGluing
open FrozenMetricGramComparison BasisChartCoordinates BasisChartDifferentialTransport
open CanonicalRiemannianDistance SmoothScalarDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p)) {n : ℕ}

/-- Actual original intrinsic Lipschitz control constructs genuinely smooth
uniform approximants with a UNIVERSAL actual metric derivative bound 9K+ε.
The original observable need not be smooth, and K=0/zero-dimensional models are included. -/
theorem exists_smooth_intrinsic_approximation (e : Module.Basis (Fin n) ℝ E)
    (f : C(M,ℝ)) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K (f : M → ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : scalarAlgebra (E := E) (M := M),
      (∀ p, |(F : M → ℝ) p-f p| < ε) ∧
      (∀ (p : M) (v : E), |scalarDifferential (F : M → ℝ) p v| ≤
        (9*(K : ℝ)+ε)*Real.sqrt (g.inner p v v)) := by
  classical
  let μ := (Pi.basisFun ℝ (Fin n)).addHaar
  obtain ⟨C,hA⟩ := exists_intrinsic_smoothing_cover g e μ f K hLip
  let φ := partition e C
  obtain ⟨H,hH,hG⟩ := exists_partition_gluing_bound g φ
  let δ : ℝ := ε/(2*(H+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have heδ : (H+1)*δ = ε/2 := by dsimp only [δ]; field_simp
  have hδε : δ < ε := by nlinarith [mul_nonneg hH.le hδ.le]
  have hHδε : H*δ < ε := by linarith
  choose F hF hv hD using fun i : Fin C.count => hA i δ hδ
  let h : Fin C.count → M → ℝ := fun i => scalarPullback e (C.center i) (F i)
  have hs (i : Fin C.count) (p : M) (hp : p ∈ tsupport (φ i)) :
      p ∈ (chartAt E (C.center i)).source ∧
        e.equivFunL ((chartAt E (C.center i)) p) ∈
          Metric.closedBall (basisPoint e (C.center i)) (4*C.radius i) := by
    have hi := partition_subordinate e C i hp
    refine ⟨hi.1, ?_⟩
    change dist (e.equivFunL ((chartAt E (C.center i)) p)) (basisPoint e (C.center i)) ≤ 4*C.radius i
    have hd : dist (e.equivFunL ((chartAt E (C.center i)) p)) (basisPoint e (C.center i)) < C.radius i/16 := hi.2
    have hr := C.radius_pos i
    linarith
  have hh : ∀ i, ∀ p ∈ tsupport (φ i), ContMDiffAt (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (h i) p := by
    intro i p hp
    have hi := (hs i p hp).1
    exact (scalarPullback_contMDiffOn e (C.center i) (F i) (hF i) p hi).contMDiffAt
      ((chartAt E (C.center i)).open_source.mem_nhds hi)
  have hval : ∀ i, ∀ p ∈ tsupport (φ i), |h i p-f p| ≤ δ := by
    intro i p hp
    have hi := hs i p hp
    have hv' := hv i (e.equivFunL ((chartAt E (C.center i)) p)) hi.2
    have hinv : basisInverseChart e (C.center i) (e.equivFunL ((chartAt E (C.center i)) p)) = p := by
      simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
        (chartAt E (C.center i)).left_inv hi.1]
    rw [hinv] at hv'
    exact hv'.le
  have hdiff : ∀ i, ∀ p ∈ tsupport (φ i), ∀ v : E,
      |scalarDifferential (h i) p v| ≤ (9*(K : ℝ))*Real.sqrt (g.inner p v v) := by
    intro i p hp v
    have hi := hs i p hp
    change |id (α := ℝ) (mfderiv (𝓘(ℝ,E)) 𝓘(ℝ) (scalarPullback e (C.center i) (F i)) p v)| ≤ _
    rw [scalarPullback_mfderiv_apply e (C.center i) (F i) (hF i) p hi.1 v]
    have hd := hD i (e.equivFunL ((chartAt E (C.center i)) p)) hi.2 (basisReadout e (C.center i) p v)
    have he : gramNorm (basisCoordinateMetric g e (C.center i))
        (e.equivFunL ((chartAt E (C.center i)) p)) (basisReadout e (C.center i) p v) =
        Real.sqrt (g.inner p v v) :=
      congrArg Real.sqrt (metric_pairing_basisCoordinates g e (C.center i) p hi.1 v v).symm
    rw [he] at hd
    exact hd
  have hg := hG f h (9*(K : ℝ)) δ (by positivity) hδ.le hh hval hdiff
  let A : scalarAlgebra (E := E) (M := M) := ⟨⟨gluedScalar φ h,hg.1.continuous⟩,hg.1⟩
  refine ⟨A,?_,?_⟩
  · intro p
    exact (hg.2.1 p).trans_lt hδε
  · intro p v
    exact (hg.2.2 p v).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end NumStability.Geometry.Manifold.RiemannianGlobalIntrinsicSmoothing
