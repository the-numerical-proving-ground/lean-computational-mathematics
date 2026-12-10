import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs

/-!
# Positive semidefiniteness and matrix order: statement

Symmetry is explicit in `RawPSD`. The eigenvalue characterization is stated
for complete real orthonormal spectral data; binary order uses the difference.
-/

noncomputable section
open scoped BigOperators
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- Nonnegative eigenvalues characterize the symmetric quadratic-form predicate,
and the order relation is exactly positivity of the difference. -/
def positiveSemidefiniteOrderStatement : Prop :=
  (∀ (n : ℕ) (X : RealMatrix n) (lam : Fin n → ℝ) (U : RealMatrix n),
    RawSpectralData X lam U → (RawPSD X ↔ ∀ i, 0 ≤ lam i)) ∧
  (∀ (n : ℕ) (X Y : RealMatrix n),
    RawSymmetric X → RawSymmetric Y → (RawLE X Y ↔ RawPSD (Y - X)))

end NumStability.HDP.Contract
