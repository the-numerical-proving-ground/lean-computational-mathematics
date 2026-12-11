import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs

/-!
# Johnson–Lindenstrauss lemma for random projection matrices

Rank-`m` orthogonal projections of `ℝⁿ` are represented by symmetric idempotent matrices of
trace `m`, with the Borel structure of the matrix entries. There are absolute constants
`C, c > 0` such that for every finite set `X` of `N ≥ 1` points of `ℝⁿ`, every `ε > 0`, every
`0 < m ≤ n` with `m ≥ C ε⁻² log N`, and every random projection matrix `E` whose law is
invariant under orthogonal conjugation, with probability at least `1 - 2 exp(-c ε² m)` the map
`√(n/m) E` multiplies all pairwise distances in `X` by a factor between `1 - ε` and `1 + ε`.
One-point sets and `m = n` are included.
-/
namespace NumStability.HDP.Contract
open MeasureTheory
open NumStability.HDP.ProjectorMatrixGrassmannian

/-- Johnson–Lindenstrauss lemma: for a uniformly random rank-`m` projection matrix, all pairwise
distances of a finite set are preserved up to `1 ± ε` with probability at least
`1 - 2 exp(-c ε² m)`, with absolute constants. -/
def johnsonLindenstraussLemmaStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n N : ℕ), 0 < n → 0 < N →
    ∀ X : Finset (Euclidean n), X.card = N →
    ∀ ε : ℝ, 0 < ε →
    ∀ m : ℕ, 0 < m → m ≤ n → (C / ε ^ 2) * Real.log (N : ℝ) ≤ (m : ℝ) →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (E : Ω → Grassmannian n m), UniformRandomProjector n m μ E →
      1 - 2 * Real.exp (-(c * ε ^ 2 * (m : ℝ))) ≤ μ.real
        {ω | ∀ x ∈ X, ∀ y ∈ X,
          (1 - ε) * ‖x - y‖ ≤
              ‖scaledProjection n m (E ω) x - scaledProjection n m (E ω) y‖ ∧
          ‖scaledProjection n m (E ω) x - scaledProjection n m (E ω) y‖ ≤
              (1 + ε) * ‖x - y‖}

end NumStability.HDP.Contract
