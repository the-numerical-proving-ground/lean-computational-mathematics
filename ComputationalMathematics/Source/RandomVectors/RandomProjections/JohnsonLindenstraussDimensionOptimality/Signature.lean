import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Optimality of the Johnson–Lindenstrauss dimension for small distortion

There are constants `c > 0` and `0 < η₀ < 1/2` such that for all integers `N, d ≥ 2` and every
`η` with `(log₂ N)^(5001/10000) / √(min(N, d)) < η < η₀` there is a set `T` of exactly `N`
points of `ℝᵈ` with the following property: if a map `f : T → ℝᵐ`, for any `m`, satisfies
`(1 - η)‖p - q‖² ≤ ‖f p - f q‖² ≤ (1 + η)‖p - q‖²` for all `p, q ∈ T`, then
`m ≥ c η⁻² log₂(η² N)`.

With the same constants the bound also holds for unsquared distances, with `η` replaced by
`2ε + ε²`: if `ε > 0`, the number `2ε + ε²` lies in the same range, and
`(1 - ε)‖p - q‖ ≤ ‖f p - f q‖ ≤ (1 + ε)‖p - q‖` for all `p, q ∈ T`, then
`m ≥ c (2ε + ε²)⁻² log₂((2ε + ε²)² N)`.
-/
noncomputable section
namespace NumStability.HDP.Contract.JohnsonLindenstraussDimensionOptimality

/-- Lower bounds on the dimension `m` of any near-isometric embedding of a suitable `N`-point
set, for squared and for unsquared distances, with shared constants. -/
def Statement : Prop :=
    ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ η₀ < 1 / 2 ∧
      (∀ (N d : ℕ) (η : ℝ), 2 ≤ N → 2 ≤ d →
        (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
          Real.sqrt (min (N : ℝ) (d : ℝ)) < η → η < η₀ →
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = N ∧
          ∀ m : ℕ, ∀ f : T → EuclideanSpace ℝ (Fin m),
            (∀ p q : T,
              (1 - η) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
                ‖f p - f q‖ ^ 2 ∧
              ‖f p - f q‖ ^ 2 ≤ (1 + η) *
                ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ^ 2) →
            c * (1 / η ^ 2) * Real.logb 2 (η ^ 2 * (N : ℝ)) ≤ (m : ℝ)) ∧
      (∀ (N d : ℕ) (ε : ℝ), 2 ≤ N → 2 ≤ d → 0 < ε →
        (Real.logb 2 (N : ℝ)) ^ (5001 / 10000 : ℝ) /
          Real.sqrt (min (N : ℝ) (d : ℝ)) < 2 * ε + ε ^ 2 →
        2 * ε + ε ^ 2 < η₀ →
        ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = N ∧
          ∀ m : ℕ, ∀ f : T → EuclideanSpace ℝ (Fin m),
            (∀ p q : T,
              (1 - ε) * ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖ ≤
                ‖f p - f q‖ ∧
              ‖f p - f q‖ ≤ (1 + ε) *
                ‖(p : EuclideanSpace ℝ (Fin d)) - (q : EuclideanSpace ℝ (Fin d))‖) →
            c * (1 / (2 * ε + ε ^ 2) ^ 2) *
              Real.logb 2 ((2 * ε + ε ^ 2) ^ 2 * (N : ℝ)) ≤ (m : ℝ))

end NumStability.HDP.Contract.JohnsonLindenstraussDimensionOptimality
