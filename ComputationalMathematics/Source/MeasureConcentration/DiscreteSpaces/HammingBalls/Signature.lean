import ComputationalMathematics.HDP.Metric.Hamming.Basic

/-!
# Hamming balls in the normalized Hamming cube

On the cube `{0,1}ⁿ`, `n ≥ 1`, with the normalized Hamming distance
`d(x, y) = #{i | xᵢ ≠ yᵢ} / n`, a Hamming ball is a closed ball `{y | d(x, y) ≤ t}`
with center `x` and radius `t ≥ 0`. The balls of nonnegative radius, the balls of
positive radius, and the balls of positive radius for the raw Hamming distance form
the same family, and the empty set is not a ball. The closed neighborhood of a
singleton is the ball around it, `d(x, y) ≤ t` holds iff `dist_H(x, y) ≤ n t`, balls
of radius below `1/n` (in particular of radius `0` and `1/(2n)`) are singletons, and
balls of radius at least `1` are the whole cube.
-/

noncomputable section
namespace NumStability.HDP.Contract.HammingBalls
open NumStability.HDP.Coding
open NumStability.HDP.Metric.Hamming

/-- The binary cube `{0,1}ⁿ`, as binary words of length `n`. -/
abbrev Cube (n : ℕ) := BinaryWord n

/-- The closed `t`-neighborhood of a set for the normalized Hamming distance: the
points within distance `t` of some point of `A`. -/
def neighborhood {n : ℕ} (A : Set (Cube n)) (t : ℝ) : Set (Cube n) :=
  {y | ∃ z ∈ A, normalizedDistance y z ≤ t}

/-- The closed ball of radius `t` around `x` for the normalized Hamming distance. -/
def pointBall {n : ℕ} (x : Cube n) (t : ℝ) : Set (Cube n) :=
  {y | normalizedDistance x y ≤ t}

/-- The closed ball of radius `s` around `x` for the raw Hamming distance (the number
of differing coordinates). -/
def rawBall {n : ℕ} (x : Cube n) (s : ℝ) : Set (Cube n) :=
  {y | (hammingDist x y : ℝ) ≤ s}

/-- `A` is a closed normalized Hamming ball of positive radius. -/
def positiveBall {n : ℕ} (A : Set (Cube n)) : Prop :=
  ∃ x t, 0 < t ∧ A = pointBall x t

/-- `A` is a closed normalized Hamming ball of nonnegative radius. -/
def nonnegativeBall {n : ℕ} (A : Set (Cube n)) : Prop :=
  ∃ x t, 0 ≤ t ∧ A = pointBall x t

/-- A Hamming ball: a closed normalized Hamming ball of some nonnegative radius. -/
def IsHammingBall {n : ℕ} (A : Set (Cube n)) : Prop :=
  ∃ x t, 0 ≤ t ∧ A = pointBall x t

/-- Basic properties of Hamming balls in every dimension `n ≥ 1`: the families of
balls with nonnegative, positive and positive raw radii coincide, the empty set is
not a ball, singleton neighborhoods are balls, normalized and raw radii differ by
the factor `n`, balls of radius below `1/n` are singletons, and balls of radius at
least one are the whole cube. -/
def hammingBallsStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ A : Set (Cube n), IsHammingBall A ↔ nonnegativeBall A) ∧
    (∀ A : Set (Cube n), IsHammingBall A ↔ positiveBall A) ∧
    (¬ IsHammingBall (∅ : Set (Cube n))) ∧
    (∀ (x : Cube n) (t : ℝ), neighborhood {x} t = pointBall x t) ∧
    (∀ (x : Cube n) (t : ℝ) (y : Cube n),
      y ∈ pointBall x t ↔ (hammingDist x y : ℝ) ≤ (n : ℝ) * t) ∧
    (∀ (x : Cube n) (t : ℝ), pointBall x t = rawBall x ((n : ℝ) * t)) ∧
    (∀ A : Set (Cube n), positiveBall A ↔ nonnegativeBall A) ∧
    (∀ A : Set (Cube n),
      positiveBall A ↔ ∃ x s, 0 < s ∧ A = rawBall x s) ∧
    (∀ x : Cube n,
      pointBall x 0 = {x} ∧ pointBall x (1 / (2 * (n : ℝ))) = {x}) ∧
    (∀ (x : Cube n) (t : ℝ), 0 ≤ t → t < 1 / (n : ℝ) → pointBall x t = {x}) ∧
    (∀ (x : Cube n) (t : ℝ), 1 ≤ t → pointBall x t = Set.univ)

end NumStability.HDP.Contract.HammingBalls
