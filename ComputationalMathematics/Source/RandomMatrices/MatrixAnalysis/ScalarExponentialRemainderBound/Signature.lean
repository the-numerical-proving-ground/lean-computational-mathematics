import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A quadratic bound for the scalar exponential

For real `z` with `|z| < 3`, `e^z ≤ 1 + z + (z²/2) / (1 - |z|/3)`. Consequently, for `K > 0`,
`|θ| < 3/K` and every `x` with `|x| ≤ K`,
`e^{θx} ≤ 1 + θx + ((θ²/2) / (1 - |θ| K / 3)) x²`,
with one coefficient that works uniformly on the closed interval `[-K, K]`.
-/
namespace NumStability.HDP.Contract

/-- The bound `e^z ≤ 1 + z + (z²/2) / (1 - |z|/3)` for `|z| < 3`, and its uniform version
for `e^{θx}` with `|x| ≤ K` and `|θ| < 3/K`. -/
def scalarExponentialRemainderBoundStatement : Prop :=
  (∀ z : ℝ, |z| < 3 →
    Real.exp z ≤ 1 + z + (1 / (1 - |z| / 3)) * (z ^ 2 / 2)) ∧
  ∀ K : ℝ, 0 < K → ∀ theta : ℝ, |theta| < 3 / K → ∀ x : ℝ, |x| ≤ K →
    Real.exp (theta * x) ≤ 1 + theta * x +
      ((theta ^ 2 / 2) / (1 - |theta| * K / 3)) * x ^ 2

end NumStability.HDP.Contract
