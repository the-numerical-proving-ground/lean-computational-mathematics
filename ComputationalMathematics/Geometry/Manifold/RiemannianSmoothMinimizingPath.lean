import ComputationalMathematics.Geometry.Manifold.RiemannianMetricSegmentSmoothExtension
import ComputationalMathematics.Geometry.Manifold.RiemannianMetricSegmentEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Actual smooth paths attaining the supplied-metric path distance

The proved actual almost-everywhere speed evaluates the literal path length
of the constructed segment. The pinned path-length congruence theorem transfers
that length to its actual smooth open extension; no endpoint derivative of the
clipped segment is asserted. Summing actual distance bounds on finitely many
C1 pieces gives the lower bound for every stated piecewise-C1 competitor.
The supplied metric and original finite model, charts, and tangent structures
are unchanged, including dimension zero and coincident endpoints. The only
scoped fiber norm is the actual supplied-metric path-length structure.
Connection covariant acceleration remains a separate theorem, and no name
here identifies a metric segment with a connection geodesic by definition.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators
namespace NumStability.Geometry.Manifold.RiemannianSmoothMinimizingPath

open CanonicalRiemannianDistance RiemannianMetricSegmentAEDerivative
open RiemannianMetricSegmentEnergy RiemannianMetricSegmentSmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))

set_option backward.isDefEq.respectTransparency false in
/-- The actual segment's literal supplied-metric path length is the actual
endpoint distance. Only the already-proved a.e. speed is used. -/
theorem canonicalPathELength_segment (x y : M) :
    canonicalPathELength g (segmentCurve g x y) 0 1 = canonicalEDist g x y := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓘(ℝ, E)) (segmentCurve g x y) 0 1 = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ = ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((canonicalEDist g x y).toReal) := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [segment_velocity_ae_Icc g x y] with t ht hcc
      rw [← ofReal_norm, (ht hcc).1]
    _ = canonicalEDist g x y := by
      rw [setLIntegral_const, Real.volume_Icc]
      simp only [sub_zero, ENNReal.ofReal_one, mul_one]
      exact ENNReal.ofReal_toReal (canonicalEDist_lt_top g x y).ne

set_option backward.isDefEq.respectTransparency false in
/-- Equality on the actual closed interval transfers its true length to an
ordinary curve. No velocity or smoothness oracle is an input. -/
theorem canonicalPathELength_eq_of_eqOn_segment (x y : M) (Λ : ℝ → M)
    (hΛ : EqOn Λ (segmentCurve g x y) (Icc (0 : ℝ) 1)) :
    canonicalPathELength g Λ 0 1 = canonicalEDist g x y := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, E)) p) :=
    ⟨g.toRiemannianMetric⟩
  calc
    canonicalPathELength g Λ 0 1 = canonicalPathELength g (segmentCurve g x y) 0 1 :=
      Manifold.pathELength_congr hΛ
    _ = canonicalEDist g x y := canonicalPathELength_segment g x y

omit [FiniteDimensional ℝ E] [T3Space M] [PreconnectedSpace M] [CompactSpace M] in
/-- Every finite piecewise-C1 competitor has total actual arclength at least
the actual distance between its endpoints. Repeated partition times, no
pieces, and empty model bases are allowed. -/
theorem canonicalEDist_le_piecewise_C1_length (γ : ℝ → M) (τ : ℕ → ℝ) (n : ℕ)
    (horder : ∀ i < n, τ i ≤ τ (i + 1))
    (hC1 : ∀ i < n, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ
      (Icc (τ i) (τ (i + 1)))) :
    canonicalEDist g (γ (τ 0)) (γ (τ n)) ≤
      ∑ i ∈ Finset.range n, canonicalPathELength g γ (τ i) (τ (i + 1)) := by
  have hchain : ∀ k : ℕ, (∀ i < k, τ i ≤ τ (i + 1)) →
      (∀ i < k, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ
        (Icc (τ i) (τ (i + 1)))) →
      canonicalEDist g (γ (τ 0)) (γ (τ k)) ≤
        ∑ i ∈ Finset.range k, canonicalPathELength g γ (τ i) (τ (i + 1)) := by
    intro k
    induction k with
    | zero =>
        intro _ _
        simp only [canonicalEDist_self, Finset.range_zero, Finset.sum_empty, le_refl]
    | succ k ih =>
        intro ho hc
        have hprev := ih (fun i hi => ho i (Nat.lt_succ_of_lt hi))
          (fun i hi => hc i (Nat.lt_succ_of_lt hi))
        calc
          _ ≤ canonicalEDist g (γ (τ 0)) (γ (τ k)) +
              canonicalEDist g (γ (τ k)) (γ (τ (k + 1))) :=
            canonicalEDist_triangle g _ _ _
          _ ≤ (∑ i ∈ Finset.range k, canonicalPathELength g γ (τ i) (τ (i + 1))) +
              canonicalPathELength g γ (τ k) (τ (k + 1)) :=
            add_le_add hprev (canonicalEDist_le_length g (hc k (Nat.lt_succ_self k))
              (ho k (Nat.lt_succ_self k)))
          _ = _ := (Finset.sum_range_succ _ k).symm
  exact hchain n horder hC1

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric produces a curve smooth on an OPEN neighborhood of the
closed unit interval, with both genuine endpoints and arclength exactly the
distance. Its arclength is at most that of every finite piecewise-C1 competitor
with those endpoints. No minimizing or regularity callback is assumed. -/
theorem exists_smooth_minimizing_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ E) (x y : M) :
    ∃ (Λ : ℝ → M) (δ₀ δ₁ : ℝ), 0 < δ₀ ∧ 0 < δ₁ ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ Λ (Ioo (-δ₀) (1 + δ₁)) ∧
      EqOn Λ (segmentCurve g x y) (Icc (0 : ℝ) 1) ∧ Λ 0 = x ∧ Λ 1 = y ∧
      canonicalPathELength g Λ 0 1 = canonicalEDist g x y ∧
      ∀ (γ : ℝ → M) (τ : ℕ → ℝ) (n : ℕ),
        (∀ i < n, τ i ≤ τ (i + 1)) →
        (∀ i < n, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 γ
          (Icc (τ i) (τ (i + 1)))) →
        γ (τ 0) = x → γ (τ n) = y →
        canonicalPathELength g Λ 0 1 ≤
          ∑ i ∈ Finset.range n, canonicalPathELength g γ (τ i) (τ (i + 1)) := by
  obtain ⟨Λ, δ₀, δ₁, hδ₀, hδ₁, hΛ, he, hx, hy⟩ := exists_smooth_open_extension g e x y
  have hlength := canonicalPathELength_eq_of_eqOn_segment g x y Λ he
  refine ⟨Λ, δ₀, δ₁, hδ₀, hδ₁, hΛ, he, hx, hy, hlength, ?_⟩
  intro γ τ n ho hc hγx hγy
  rw [hlength]
  have h := canonicalEDist_le_piecewise_C1_length g γ τ n ho hc
  rw [hγx, hγy] at h
  exact h

end NumStability.Geometry.Manifold.RiemannianSmoothMinimizingPath
