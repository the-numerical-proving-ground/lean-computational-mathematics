import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs

/-!
# Comparability in the positive semidefinite order

On real symmetric `n × n` matrices, the positive semidefinite order (`X ≼ Y` when `Y - X` is
positive semidefinite) is reflexive, antisymmetric and transitive in every dimension. Any two
symmetric matrices are comparable exactly when `n ≤ 1`, and for every `n ≥ 2` there is a pair of
symmetric matrices neither of which dominates the other.
-/

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- Any two real symmetric `n × n` matrices are comparable in the positive semidefinite
order. -/
def psdOrderSymmetricTotal (n : ℕ) : Prop :=
  ∀ X Y : RealMatrix n, RawSymmetric X → RawSymmetric Y → RawLE X Y ∨ RawLE Y X

/-- The partial-order laws of the positive semidefinite order on symmetric matrices, totality
exactly in dimensions zero and one, and incomparable pairs in every dimension at least two. -/
def positiveSemidefiniteOrderComparabilityStatement : Prop :=
  ∀ n : ℕ,
    (∀ X : RealMatrix n, RawSymmetric X → RawLE X X) ∧
    (∀ X Y : RealMatrix n, RawSymmetric X → RawSymmetric Y →
      RawLE X Y → RawLE Y X → X = Y) ∧
    (∀ X Y Z : RealMatrix n, RawSymmetric X → RawSymmetric Y → RawSymmetric Z →
      RawLE X Y → RawLE Y Z → RawLE X Z) ∧
    (psdOrderSymmetricTotal n ↔ n ≤ 1) ∧
    (2 ≤ n → ∃ X Y : RealMatrix n,
      RawSymmetric X ∧ RawSymmetric Y ∧ ¬RawLE X Y ∧ ¬RawLE Y X)
end NumStability.HDP.Contract
