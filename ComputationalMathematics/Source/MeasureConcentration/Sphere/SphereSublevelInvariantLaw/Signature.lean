import ComputationalMathematics.HDP.Metric.Sphere.Defs
import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sphere sublevel neighborhoods for orthogonally invariant laws

The neighborhood bound for median sublevel sets on the sphere of radius `√n` in
`ℝⁿ`, `n ≥ 1`, where the random point `X` is specified by the invariance of the law of
its normalized coordinates under every orthogonal matrix, reflections included,
tested on all Borel sets. Lipschitz constants and neighborhoods are those of the
Euclidean metric on the sphere, and the optimal nonnegative Lipschitz constant of
`f` is one. For every median `M` of `f(X)` and every `t ≥ 0`, the probability that `X`
lies in the closed `t`-neighborhood of `{f ≤ M}` is at most `P(f(X) ≤ M + t)`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants

namespace NumStability.HDP.Contract.SphereSublevelInvariantLaw

/-- The normalized coordinates `x/√n ∈ ℝⁿ` of a point of the sphere of radius `√n`. -/
def Coordinates (n : ℕ) (x : RadiusSphere (Euclidean n) (Real.sqrt n)) : Fin n → ℝ :=
  fun i => (Real.sqrt n)⁻¹ * WithLp.ofLp x.val i

/-- `Q` is an orthogonal `n × n` matrix: `Σₖ Qₖᵢ Qₖⱼ = δᵢⱼ`. -/
def Orthogonal (n : ℕ) (Q : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, (∑ k, Q k i * Q k j) = if i = j then 1 else 0

/-- The matrix-vector product `x ↦ Q x` on `ℝⁿ`. -/
def Action (n : ℕ) (Q : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, Q i j * x j

/-- The law of the normalized coordinates of `X` is invariant under every orthogonal
matrix, tested on all Borel sets of `ℝⁿ`. -/
def Invariant {Ω : Type u} [MeasurableSpace Ω] (n : ℕ)
    (μ : Measure Ω) (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)) : Prop :=
  ∀ Q : Fin n → Fin n → ℝ, Orthogonal n Q →
    ∀ B : Set (Fin n → ℝ), MeasurableSet B →
      μ {ω | Coordinates n (X ω) ∈ B} =
        μ {ω | Action n Q (Coordinates n (X ω)) ∈ B}

/-- For every `n ≥ 1`, every random point of the sphere of radius `√n` with
orthogonally invariant normalized coordinates, every function with optimal
nonnegative Lipschitz constant one, every median `M` and every `t ≥ 0`: the
probability of the closed `t`-neighborhood of `{f ≤ M}` is at most
`P(f(X) ≤ M + t)`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n)
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → Invariant n μ X →
    ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
      (nonnegativeAdmissible f).Nonempty → sInf (nonnegativeAdmissible f) = 1 →
      ∀ M : ℝ,
        (1 / 2 : ENNReal) ≤ μ {ω | f (X ω) ≤ M} →
        (1 / 2 : ENNReal) ≤ μ {ω | M ≤ f (X ω)} →
        ∀ t : ℝ, 0 ≤ t →
          let A : Set (RadiusSphere (Euclidean n) (Real.sqrt n)) := {x | f x ≤ M}
          μ {ω | X ω ∈ closedRadiusNeighborhood A t} ≤
            μ {ω | f (X ω) ≤ M + t}


end NumStability.HDP.Contract.SphereSublevelInvariantLaw
