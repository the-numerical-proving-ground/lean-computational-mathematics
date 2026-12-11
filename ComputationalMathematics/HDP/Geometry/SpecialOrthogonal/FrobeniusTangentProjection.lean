import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.FrobeniusMultiplication
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Frobenius projection onto the actual orthogonality tangent kernel

The polynomial matrix formula is identified with the canonical orthogonal
projection onto the actual constraint derivative kernel. No connection or
curvature is postulated.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusTangentProjection
open OrthogonalLinearization OrthogonalFixedSkew SymmetricConstraintCalculus OrthogonalLocalFiber

/-- Real square matrices as a normed ring under the Frobenius norm. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices as a normed `ℝ`-algebra under the Frobenius norm. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra
/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  FrobeniusInnerProduct.matrixInnerProductSpace n
local instance matrixFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (Mat n) :=
  Matrix.finiteDimensional

theorem inner_symmetric_skew_zero {n : ℕ} (S K : Mat n)
    (hS : S.transpose = S) (hK : K.transpose = -K) : inner ℝ S K = 0 := by
  rw [FrobeniusInnerProduct.inner_matrix_eq_trace, hS]
  have h : Matrix.trace (S * K) = -Matrix.trace (S * K) := by
    calc
      Matrix.trace (S * K) = Matrix.trace ((S * K).transpose) :=
        (Matrix.trace_transpose _).symm
      _ = -Matrix.trace (K * S) := by
        rw [Matrix.transpose_mul, hK, hS, neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (S * K) := by rw [Matrix.trace_mul_comm]
  linarith

private theorem half_skew_transpose {n : ℕ} (X : Mat n) :
    ((1 / 2 : ℝ) • (X - X.transpose)).transpose =
      -((1 / 2 : ℝ) • (X - X.transpose)) := by
  ext i j
  change (1 / 2 : ℝ) * (X j i - X i j) = -((1 / 2 : ℝ) * (X i j - X j i))
  ring

private theorem residual_symmetric {n : ℕ} (X : Mat n) :
    (X - (1 / 2 : ℝ) • (X - X.transpose)).transpose =
      X - (1 / 2 : ℝ) • (X - X.transpose) := by
  ext i j
  change X j i - (1 / 2 : ℝ) * (X j i - X i j) =
    X i j - (1 / 2 : ℝ) * (X i j - X j i)
  ring

/-- The canonical skew projection has its literal half-difference formula. -/
theorem skew_starProjection_apply {n : ℕ} (X : Mat n) :
    (skewAdjointMatricesSubmodule (1 : Mat n)).starProjection X =
      (1 / 2 : ℝ) • (X - X.transpose) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (mem_skew_iff _).mpr (half_skew_transpose X)
  · intro K hK
    exact inner_symmetric_skew_zero _ K (residual_symmetric X)
      ((mem_skew_iff K).mp hK)

/-- The matrix polynomial to be identified with the actual tangent projection. -/
def projectionFormula {n : ℕ} (A X : Mat n) : Mat n :=
  A * ((1 / 2 : ℝ) • (A.transpose * X - X.transpose * A))

theorem kernel_starProjection_apply {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (X : Mat n) :
    (derivative A).ker.starProjection X = projectionFormula A X := by
  let Z := A.transpose * X
  let Q := (1 / 2 : ℝ) • (Z - Z.transpose)
  have hQ : Q.transpose = -Q := half_skew_transpose Z
  have hformula : projectionFormula A X = A * Q := by
    dsimp [projectionFormula, Q, Z]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hformula]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change derivative A (A * Q) = 0
    rw [derivative_eq_zero_iff, linearization_mul A hA Q, hQ, add_neg_cancel]
  · intro W hW
    let L := A.transpose * W
    have hW' : orthogonalityLinearization A W = 0 :=
      (derivative_eq_zero_iff A W).mp hW
    have hL : L.transpose = -L := (canonical_skew_factor A hA W hW').1
    have hWrec : W = A * L := (reconstruct_from_transpose_mul A hA W).symm
    have hres : X - A * Q = A * (Z - Q) := by
      rw [Matrix.mul_sub, reconstruct_from_transpose_mul A hA X]
    rw [hres, hWrec, FrobeniusMultiplication.inner_mul_left A hA]
    exact inner_symmetric_skew_zero (Z - Q) L (residual_symmetric Z) hL

/-- Smoothness is a polynomial statement on the full ambient matrix space. -/
theorem contDiff_projectionFormula (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Mat n × Mat n => projectionFormula p.1 p.2) := by
  have h₁ : ContDiff ℝ ∞ (fun p : Mat n × Mat n => p.1.transpose) :=
    (OrthogonalConstraintCalculus.transposeCLM n).contDiff.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun p : Mat n × Mat n => p.2.transpose) :=
    (OrthogonalConstraintCalculus.transposeCLM n).contDiff.comp contDiff_snd
  exact contDiff_fst.mul ((contDiff_const (c := (1 / 2 : ℝ))).smul
    ((h₁.mul contDiff_snd).sub (h₂.mul contDiff_fst)))

end NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusTangentProjection
