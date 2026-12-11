import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic

/-!
# The Hessian matrix and second partial derivatives

Let `U : ℝⁿ → ℝ` (any `n`, including `n = 0`) be differentiable on a neighborhood of `x`, with
derivative `DU` differentiable at `x`. Then the coordinate partial derivatives of `U` at `x`
exist and are given by `DU(x)`; the iterated partial derivatives `∂ᵢ∂ⱼU(x)` exist in both
orders and equal the entry `D²U(x)(eᵢ, eⱼ)` of the Hessian matrix; and the Hessian matrix is
symmetric. No continuity of the second derivative is assumed.
-/

noncomputable section
open Filter
open scoped Topology

namespace NumStability.HDP.Contract.PotentialHessian

/-- Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standard basis vector `eᵢ`. -/
def coordinateVector {n : ℕ} (i : Fin n) : Euclidean n :=
  EuclideanSpace.single i 1

/-- The line `t ↦ x + t eᵢ` through `x` in the coordinate direction `i`. -/
def coordinateLine {n : ℕ} (x : Euclidean n) (i : Fin n) (t : ℝ) : Euclidean n :=
  x + t • coordinateVector i

/-- The partial derivative `∂ᵢU(x)`: the derivative of `t ↦ U(x + t eᵢ)` at `0`. -/
def coordinatePartial {n : ℕ} (U : Euclidean n → ℝ) (i : Fin n)
    (x : Euclidean n) : ℝ :=
  deriv (fun t : ℝ => U (coordinateLine x i t)) 0

/-- The Hessian matrix: the entries `D²U(x)(eᵢ, eⱼ)` of the second Fréchet derivative in the
standard basis. -/
def hessian {n : ℕ} (U : Euclidean n → ℝ) (x : Euclidean n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ U) x (coordinateVector i) (coordinateVector j)

/-- If `U` is differentiable near `x` and its derivative is differentiable at `x`, then the
first partial derivatives exist, the iterated partial derivatives exist in both orders and
equal the Hessian entries, and the Hessian is symmetric. The derivatives are asserted to exist
(`HasDerivAt`), not only to have the stated values. -/
def potentialHessianStatement : Prop :=
  ∀ (n : ℕ) (U : Euclidean n → ℝ) (x : Euclidean n),
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ U y) →
    DifferentiableAt ℝ (fderiv ℝ U) x →
      (∀ i : Fin n,
        HasDerivAt (fun t : ℝ => U (coordinateLine x i t))
          (fderiv ℝ U x (coordinateVector i)) 0) ∧
      (∀ i j : Fin n,
        HasDerivAt
          (fun t : ℝ => coordinatePartial U j (coordinateLine x i t))
          (hessian U x i j) 0 ∧
        HasDerivAt
          (fun t : ℝ => coordinatePartial U i (coordinateLine x j t))
          (hessian U x i j) 0 ∧
        hessian U x i j = coordinatePartial (coordinatePartial U j) i x ∧
        hessian U x i j = coordinatePartial (coordinatePartial U i) j x) ∧
      Matrix.IsSymm (hessian U x)

end NumStability.HDP.Contract.PotentialHessian
