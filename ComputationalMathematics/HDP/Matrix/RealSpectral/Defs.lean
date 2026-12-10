import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-!
# Real spectral data in coordinates

Finite-coordinate symmetry, orthonormal spectral data, spectral sums and
positive semidefinite order. These definitions expose the matrix operations
without imposing regularity on scalar functions or restricting dimension.
-/

open scoped BigOperators
namespace NumStability.HDP.Matrix.RealSpectral

/-- Real square matrices indexed by `Fin n`. -/
abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Real matrix symmetry. -/
def RawSymmetric {n : ℕ} (X : RealMatrix n) : Prop :=
  ∀ r s, X r s = X s r

/-- Complete orthonormal spectral data, including reconstruction and eigenvectors. -/
def RawSpectralData {n : ℕ} (X : RealMatrix n) (lam : Fin n → ℝ)
    (U : RealMatrix n) : Prop :=
  RawSymmetric X ∧
  (∀ i j, (∑ r : Fin n, U r i * U r j) = if i = j then 1 else 0) ∧
  (∀ r s, (∑ i : Fin n, U r i * U s i) = if r = s then 1 else 0) ∧
  (∀ r s, X r s = ∑ i : Fin n, lam i * U r i * U s i) ∧
  (∀ r i, (∑ s : Fin n, X r s * U s i) = lam i * U r i)

/-- Apply a scalar function to the eigenvalues in supplied spectral data. -/
def RawSpectralSum {n : ℕ} (f : ℝ → ℝ) (lam : Fin n → ℝ)
    (U : RealMatrix n) : RealMatrix n :=
  fun r s => ∑ i : Fin n, f (lam i) * U r i * U s i

/-- The spectral-image relation: some valid decomposition produces the image. -/
def RawSpectralImage {n : ℕ} (X : RealMatrix n) (f : ℝ → ℝ)
    (Y : RealMatrix n) : Prop :=
  ∃ (lam : Fin n → ℝ) (U : RealMatrix n),
    RawSpectralData X lam U ∧ Y = RawSpectralSum f lam U

/-- Symmetry and the nonnegative real quadratic-form condition. -/
def RawPSD {n : ℕ} (X : RealMatrix n) : Prop :=
  RawSymmetric X ∧
    ∀ v : Fin n → ℝ, 0 ≤ ∑ r : Fin n, ∑ s : Fin n, v r * X r s * v s

/-- Positive semidefinite order: the difference matrix is positive semidefinite. -/
def RawLE {n : ℕ} (X Y : RealMatrix n) : Prop := RawPSD (Y - X)

end NumStability.HDP.Matrix.RealSpectral
