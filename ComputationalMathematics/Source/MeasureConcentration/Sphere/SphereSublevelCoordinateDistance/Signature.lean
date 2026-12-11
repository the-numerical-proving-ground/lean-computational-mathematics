import ComputationalMathematics.HDP.Metric.Sphere.Defs
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sphere sublevel neighborhoods in explicit coordinates

The neighborhood bound for median sublevel sets on the sphere of radius `√n` in
`ℝⁿ`, `n ≥ 1`, with every ingredient written in coordinates. The random point `X` is
specified by the invariance of the law of its normalized coordinates `X/√n` under
every orthogonal matrix, reflections included, tested on all Borel sets of `ℝⁿ`.
Lipschitz constants and neighborhoods use the chord distance `√(Σᵢ (xᵢ - yᵢ)²)`,
written explicitly; the nonnegative Lipschitz constants of `f` form a nonempty set
with infimum one. For every median `M` of `f(X)` and every `t ≥ 0`, the probability
that `X` lies in the closed `t`-neighborhood of `{f ≤ M}` is at most
`P(f(X) ≤ M + t)`.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere

namespace NumStability.HDP.Contract.SphereSublevelCoordinateDistance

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

/-- The chord distance `√(Σᵢ (xᵢ - yᵢ)²)` between two points of the sphere of radius
`√n`, in coordinates. -/
def CoordinateDistance (n : ℕ)
    (x y : RadiusSphere (Euclidean n) (Real.sqrt n)) : ℝ :=
  Real.sqrt (∑ i : Fin n, (WithLp.ofLp x.val i - WithLp.ofLp y.val i) ^ 2)

/-- The nonnegative Lipschitz constants of `f` for the coordinate chord distance. -/
def Admissible (n : ℕ) (f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * CoordinateDistance n x y}

/-- The closed `t`-neighborhood of `A` for the coordinate chord distance: the points
within distance `t` of a point of `A`. -/
def Neighborhood (n : ℕ) (A : Set (RadiusSphere (Euclidean n) (Real.sqrt n)))
    (t : ℝ) : Set (RadiusSphere (Euclidean n) (Real.sqrt n)) :=
  {x | ∃ y ∈ A, CoordinateDistance n x y ≤ t}

/-- For every `n ≥ 1`, every random point of the sphere of radius `√n` with
orthogonally invariant normalized coordinates, every function whose coordinate
Lipschitz constants have infimum one, every median `M` and every `t ≥ 0`: the
probability of the closed `t`-neighborhood of `{f ≤ M}` is at most
`P(f(X) ≤ M + t)`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n)
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → RadiusSphere (Euclidean n) (Real.sqrt n)),
    Measurable X → Invariant n μ X →
    ∀ f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ,
      (Admissible n f).Nonempty → sInf (Admissible n f) = 1 →
      ∀ M : ℝ,
        (1 / 2 : ENNReal) ≤ μ {ω | f (X ω) ≤ M} →
        (1 / 2 : ENNReal) ≤ μ {ω | M ≤ f (X ω)} →
        ∀ t : ℝ, 0 ≤ t →
          let A : Set (RadiusSphere (Euclidean n) (Real.sqrt n)) := {x | f x ≤ M}
          μ {ω | X ω ∈ Neighborhood n A t} ≤
            μ {ω | f (X ω) ≤ M + t}


end NumStability.HDP.Contract.SphereSublevelCoordinateDistance
