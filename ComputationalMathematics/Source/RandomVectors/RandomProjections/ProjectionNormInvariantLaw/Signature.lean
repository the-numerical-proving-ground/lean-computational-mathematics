import ComputationalMathematics.Analysis.Probability.Haar.HomogeneousSpaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Norm of a projected unit vector in coordinates, for orthogonally invariant laws

Vectors and matrices are coordinate arrays, a projection of rank `m` is a symmetric idempotent
matrix of trace `m`, and an orthogonal matrix has orthonormal columns. There is an absolute
constant `c > 0` such that for `n > 0`, `m ≤ n` and every such projection `P`:
* `|‖P x‖ - ‖P y‖| ≤ ‖x - y‖` for all unit vectors `x, y`;
* for every measurable random unit vector `X` on any probability space `(Ω, μ)` such that
  `μ(X ∈ B) = μ(Q X ∈ B)` for every orthogonal matrix `Q`, reflections included, and every
  Borel set `B`, the probability that `|‖P X‖ - √(m/n)| ≥ t` is at most `2 exp(-c n t²)` for
  every `t ≥ 0`.
Ranks `0` and `n` are included.
-/

noncomputable section
universe u
open MeasureTheory
open scoped BigOperators
namespace NumStability.HDP.Contract.ProjectionNormInvariantLaw
/-- Vectors of `ℝⁿ` as coordinate arrays. -/
abbrev Vec (n : ℕ) := Fin n → ℝ
/-- Real `n × n` matrices as coordinate arrays. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
/-- The coordinate vector `x` has unit Euclidean length. -/
def Unit (n : ℕ) (x : Vec n) : Prop := (∑ i, x i ^ 2) = 1
/-- The Euclidean length of a coordinate vector. -/
def Length (n : ℕ) (x : Vec n) : ℝ := Real.sqrt (∑ i, x i ^ 2)
/-- The vector `Q x`, computed in coordinates. -/
def Action (n : ℕ) (Q : Mat n) (x : Vec n) : Vec n :=
  fun i => ∑ j, Q i j * x j
/-- The Euclidean length of `P x`, computed from the entries. -/
def ProjectionNorm (n : ℕ) (P : Mat n) (x : Vec n) : ℝ :=
  Real.sqrt (∑ i, (∑ j, P i j * x j) ^ 2)
/-- `P` is symmetric, idempotent and has trace `m`. -/
def Projector (n m : ℕ) (P : Mat n) : Prop :=
  (∀ i j, P i j = P j i) ∧
  (∀ i j, (∑ k, P i k * P k j) = P i j) ∧
  (∑ i, P i i) = (m : ℝ)
/-- `Q` has orthonormal columns: `∑ₖ Q k i * Q k j` is `1` if `i = j` and `0` otherwise. -/
def Orthogonal (n : ℕ) (Q : Mat n) : Prop :=
  ∀ i j, (∑ k, Q k i * Q k j) = if i = j then 1 else 0
/-- The norm of a projection is `1`-Lipschitz on unit vectors and, for every random unit vector
whose law is invariant under all orthogonal matrices, `‖P X‖` has a Gaussian tail around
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
        (∀ Q : Mat n, Orthogonal n Q →
          ∀ B : Set (Vec n), MeasurableSet B →
            μ {ω | X ω ∈ B} = μ {ω | Action n Q (X ω) ∈ B}) →
        ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | t ≤ |ProjectionNorm n P (X ω) -
            Real.sqrt ((m : ℝ) / (n : ℝ))|} ≤
            2 * Real.exp (-c * (n : ℝ) * t ^ 2)
end NumStability.HDP.Contract.ProjectionNormInvariantLaw
