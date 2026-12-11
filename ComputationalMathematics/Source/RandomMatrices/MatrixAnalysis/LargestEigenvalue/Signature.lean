import ComputationalMathematics.HDP.Matrix.RealSpectral.ExtremaDefs

/-! # The largest eigenvalue of a real symmetric matrix

For every real symmetric `n × n` matrix `A` with `n ≥ 1`, the set of real eigenvalues (those
with a nonzero eigenvector) is nonempty, finite and bounded above, and its supremum
`largestEigenvalue A` is an eigenvalue that bounds all others. Orthonormal spectral data exist,
and for every orthonormal spectral decomposition `(λ, U)` of `A` the eigenvalue set is the range
of `λ`, the largest eigenvalue is the supremum of that range, it equals some `λᵢ`, and it bounds
every `λᵢ`.
-/
noncomputable section
namespace NumStability.HDP.Contract.LargestEigenvalue
open NumStability.HDP.Matrix.RealSpectral

/-- In positive dimension, the largest eigenvalue of a real symmetric matrix is attained, and
every orthonormal spectral decomposition lists the eigenvalues and computes their maximum. -/
def largestEigenvalueCharacterizationStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : RealMatrix n, RawSymmetric A →
    (realEigenvalueSet A).Nonempty ∧
    (realEigenvalueSet A).Finite ∧ BddAbove (realEigenvalueSet A) ∧
    largestEigenvalue A ∈ realEigenvalueSet A ∧
    (∀ z ∈ realEigenvalueSet A, z ≤ largestEigenvalue A) ∧
    (∃ (lam : Fin n → ℝ) (U : RealMatrix n), RawSpectralData A lam U) ∧
    ∀ (lam : Fin n → ℝ) (U : RealMatrix n), RawSpectralData A lam U →
      realEigenvalueSet A = Set.range lam ∧
      largestEigenvalue A = sSup (Set.range lam) ∧
      (∃ i : Fin n, lam i = largestEigenvalue A) ∧
      ∀ i : Fin n, lam i ≤ largestEigenvalue A

end NumStability.HDP.Contract.LargestEigenvalue
