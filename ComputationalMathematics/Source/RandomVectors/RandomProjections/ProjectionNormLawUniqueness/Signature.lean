import ComputationalMathematics.HDP.Metric.Sphere.IntrinsicCoordinateLaw.Basic

/-!
# Norm of a projected unit vector, with uniqueness of the invariant law

Vectors and matrices are coordinate arrays, and a projection of rank `m` is a symmetric
idempotent matrix of trace `m`. There is an absolute constant `c > 0` such that for `n > 0`,
`m ≤ n` and every such projection `P`:
* `|‖P x‖ - ‖P y‖| ≤ ‖x - y‖` for all unit vectors `x, y`;
* for every measurable random unit vector `X` on any probability space whose events are
  invariant under every orthogonal matrix, reflections included, the law of `X` equals the law
  of every other such random unit vector (`UniqueLaw`), so it is determined without choosing a
  construction of the uniform distribution, and the probability that
  `|‖P X‖ - √(m/n)| ≥ t` is at most `2 exp(-c n t²)` for every `t ≥ 0`.
Ranks `0` and `n` are included.
-/

noncomputable section
universe u
open MeasureTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.ProjectionNormLawUniqueness
open NumStability.HDP.Metric.Sphere.IntrinsicCoordinates
/-- The Euclidean length of `P x`, computed from the entries. -/
def ProjectionNorm (n : ℕ) (P : Mat n) (x : Vec n) : ℝ :=
  Real.sqrt (∑ i, (∑ j, P i j * x j) ^ 2)
/-- `P` is symmetric, idempotent and has trace `m`. -/
def Projector (n m : ℕ) (P : Mat n) : Prop :=
  (∀ i j, P i j = P j i) ∧
  (∀ i j, (∑ k, P i k * P k j) = P i j) ∧
  (∑ i, P i i) = (m : ℝ)
/-- The norm of a projection is `1`-Lipschitz on unit vectors and, for every orthogonally
invariant random unit vector `X`, the law of `X` is unique and `‖P X‖` has a Gaussian tail around
`√(m/n)`. -/
def Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ m : ℕ, m ≤ n → ∀ P : Mat n, Projector n m P →
      (∀ x y : Vec n, Unit n x → Unit n y →
        |ProjectionNorm n P x - ProjectionNorm n P y| ≤
          Length n (fun i => x i - y i)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (X : Ω → Vec n),
        Measurable X → (∀ ω, Unit n (X ω)) →
        Invariant n μ X →
        UniqueLaw n μ X ∧
        ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | t ≤ |ProjectionNorm n P (X ω) -
            Real.sqrt ((m : ℝ) / (n : ℝ))|} ≤
            2 * Real.exp (-c * (n : ℝ) * t ^ 2)
end NumStability.HDP.Contract.ProjectionNormLawUniqueness
