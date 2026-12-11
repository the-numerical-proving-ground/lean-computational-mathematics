import ComputationalMathematics.Analysis.Geometry.SmoothConnection
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Algebraic uniqueness criterion for metric connections

A symmetric family of vectors vanishes when its inner pairings are skew in
the last two indices and the evaluation family probes every actual output.
This is the algebraic argument used to compare torsion-free metric-compatible
connections. It does not assume the index family is a vector space. The second
lemma states that the actual covariant-derivative operation determines the
existing smooth connection record. No manifold connection uniqueness theorem
is asserted before its geometric hypotheses are discharged.
-/

noncomputable section
namespace NumStability.Analysis.Geometry.ConnectionUniqueness

/-- The algebraic uniqueness argument for torsion-free metric connections.
The index family only has to supply a probe for each actual output vector. -/
theorem eq_zero_of_symmetric_of_inner_skew
    {S E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : S → S → E) (e : S → E)
    (hsym : ∀ s t, q s t = q t s)
    (hskew : ∀ s t u, inner ℝ (q s t) (e u) + inner ℝ (e t) (q s u) = 0)
    (hprobe : ∀ s t, ∃ u, e u = q s t) : ∀ s t, q s t = 0 := by
  intro s t
  have hz (u : S) : inner ℝ (q s t) (e u) = 0 := by
    have h1 := hskew s t u
    have h2 := hskew t u s
    have h3 := hskew u s t
    rw [real_inner_comm (q s u) (e t)] at h1
    rw [real_inner_comm (q t s) (e u), hsym t s] at h2
    rw [hsym u s, hsym u t, real_inner_comm (q t u) (e s)] at h3
    linarith
  obtain ⟨u, hu⟩ := hprobe s t
  have hself := hz u
  rw [hu] at hself
  exact inner_self_eq_zero.mp hself

open scoped Manifold ContDiff

/-- The actual operation determines the smooth connection record; all
remaining fields are its proposition-valued laws. -/
theorem smoothConnection_ext
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (C D : SmoothConnection I M) (h : C.covDeriv = D.covDeriv) : C = D := by
  cases C
  cases D
  cases h
  rfl

end NumStability.Analysis.Geometry.ConnectionUniqueness
