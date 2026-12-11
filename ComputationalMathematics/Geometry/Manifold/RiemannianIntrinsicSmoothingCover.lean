import ComputationalMathematics.Geometry.Manifold.RiemannianLocalIntrinsicSmoothing
import ComputationalMathematics.Geometry.Manifold.FiniteEllipticChartPartition

/-!
# Actual finite small-chart cover carrying the constructed local smoothings

The already constructed local intrinsic smoothings give
one positive chart radius at every original point. Actual compactness chooses a
finite subcover. The existing geometric cover type is populated with genuine
radii, and all local value/derivative estimates are proved for its outer balls.
No finite cover, approximation family or derivative profile is an input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory MeasureTheory.Measure
open scoped Topology Manifold ContDiff NNReal Matrix
namespace NumStability.Geometry.Manifold.RiemannianIntrinsicSmoothingCover

open RiemannianLocalIntrinsicSmoothing FiniteEllipticChartPartition
open FrozenMetricGramComparison BasisChartCoordinates BasisChartDifferentialTransport
open CanonicalRiemannianDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [IsManifold (𝓘(ℝ,E)) ∞ M] [T3Space M] [PreconnectedSpace M]
  {ι : Type*} [Fintype ι]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ,E)) p))

/-- Actual local smoothing and actual compactness construct a finite geometric
cover carrying all original intrinsic smoothing estimates on its outer balls. -/
theorem exists_intrinsic_smoothing_cover (e : Module.Basis ι ℝ E)
    (μ : Measure (ι → ℝ)) [IsAddHaarMeasure μ] (f : C(M,ℝ)) (K : ℝ≥0)
    (hLip : letI : MetricSpace M := canonicalMetricSpace g; LipschitzWith K (f : M → ℝ)) :
    ∃ C : EllipticChartCover (M := M) e,
      ∀ i : Fin C.count, ∀ ε > (0 : ℝ), ∃ F : (ι → ℝ) → ℝ, ContDiff ℝ ∞ F ∧
        (∀ y ∈ Metric.closedBall (basisPoint e (C.center i)) (4*C.radius i),
          |F y-f (basisInverseChart e (C.center i) y)| < ε) ∧
        (∀ y ∈ Metric.closedBall (basisPoint e (C.center i)) (4*C.radius i), ∀ v : ι → ℝ,
          |fderiv ℝ F y v| ≤ (9*(K : ℝ))*gramNorm (basisCoordinateMetric g e (C.center i)) y v) := by
  classical
  have hx (a : M) : basisPoint e a ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) a)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source (mem_chart_source E a)
  choose R hR hT hA using fun a : M =>
    exists_local_intrinsic_smoothing g e a (basisPoint e a) (hx a) μ f K hLip
  let r : M → ℝ := fun a => R a/4
  have hr (a : M) : 0 < r a := div_pos (hR a) (by norm_num)
  have hout (a : M) : Metric.closedBall (basisPoint e a) (4*r a) ⊆ basisChartTarget e a := by
    have he : 4*r a = R a := by dsimp only [r]; ring
    rw [he]
    exact (Metric.closedBall_subset_ball (by have h := hR a; linarith)).trans (hT a)
  let U : M → Set M := fun a => smallNeighborhood e a (r a)
  have hU (a : M) : IsOpen (U a) :=
    (chartAt E a).isOpen_inter_preimage (Metric.isOpen_ball.preimage e.equivFunL.continuous)
  have ha (a : M) : a ∈ U a := ⟨mem_chart_source E a, Metric.mem_ball_self (x := basisPoint e a) (ε := r a / 16)
    (by have h := hr a; positivity)⟩
  have hcover : (univ : Set M) ⊆ ⋃ a, U a := fun a _ => mem_iUnion.mpr ⟨a,ha a⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let J := {a : M // a ∈ t}
  let q : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let C : EllipticChartCover (M := M) e :=
    { count := Fintype.card J
      center := fun i => (q i).val
      radius := fun i => r (q i).val
      radius_pos := fun i => hr (q i).val
      outer_subset := fun i => hout (q i).val
      covers := by
        intro p
        obtain ⟨a, ha⟩ := mem_iUnion.mp (ht (mem_univ p))
        obtain ⟨hat,hp⟩ := mem_iUnion.mp ha
        refine ⟨q.symm ⟨a,hat⟩, ?_⟩
        simpa only [q.apply_symm_apply] using hp }
  refine ⟨C, ?_⟩
  intro i ε hε
  have he : 4*C.radius i = R (C.center i) := by change 4*(R (q i).val/4) = _; ring
  rw [he]
  exact hA (C.center i) ε hε

end NumStability.Geometry.Manifold.RiemannianIntrinsicSmoothingCover
