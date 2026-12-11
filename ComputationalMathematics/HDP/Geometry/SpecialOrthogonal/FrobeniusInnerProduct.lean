import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalFixedSkew
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Norm-compatible Frobenius inner products

This inner product uses the existing matrix Frobenius norm,
without replacing the normed group or its topology. Its normalization is the
literal entry sum, equivalently trace(XᵀY). The existing fixed skew submodule
inherits the same inner product and the same norm in every natural dimension.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusInnerProduct
open OrthogonalLinearization OrthogonalFixedSkew

/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) :=
  Matrix.frobeniusNormedAlgebra

/-- The unnormalized Frobenius inner product, compatible with the already
existing Frobenius norm rather than inducing a replacement norm. -/
@[instance_reducible]
def matrixInnerProductSpace (n : ℕ) : InnerProductSpace ℝ (Mat n) :=
  { (inferInstance : NormedSpace ℝ (Mat n)) with
    inner := fun X Y => ∑ i, ∑ j, X i j * Y i j
    norm_sq_eq_re_inner := by
      intro X
      change ‖(WithLp.toLp 2 fun i : Fin n =>
        WithLp.toLp 2 fun j : Fin n => X i j)‖ ^ 2 = ∑ i, ∑ j, X i j * X i j
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      simp only [pow_two]
    conj_inner_symm := by
      intro X Y
      change (∑ i, ∑ j, Y i j * X i j) = ∑ i, ∑ j, X i j * Y i j
      simp only [mul_comm]
    add_left := by
      intro X Y Z
      change (∑ i, ∑ j, (X i j + Y i j) * Z i j) =
        (∑ i, ∑ j, X i j * Z i j) + ∑ i, ∑ j, Y i j * Z i j
      simp only [add_mul, Finset.sum_add_distrib]
    smul_left := by
      intro X Y r
      change (∑ i, ∑ j, (r * X i j) * Y i j) = r * (∑ i, ∑ j, X i j * Y i j)
      simp only [mul_assoc, Finset.mul_sum] }

/-- The Frobenius inner product on real square matrices. -/
local instance matrixInner (n : ℕ) : InnerProductSpace ℝ (Mat n) := matrixInnerProductSpace n

theorem inner_matrix_eq_entry_sum {n : ℕ} (X Y : Mat n) :
    inner ℝ X Y = ∑ i, ∑ j, X i j * Y i j := rfl

theorem inner_matrix_eq_trace {n : ℕ} (X Y : Mat n) :
    inner ℝ X Y = Matrix.trace (X.transpose * Y) := by
  rw [inner_matrix_eq_entry_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The existing skew submodule inherits this norm-compatible inner product. -/
@[instance_reducible]
def skewInnerProductSpace (n : ℕ) : InnerProductSpace ℝ (Skew n) :=
  Submodule.innerProductSpace (skewAdjointMatricesSubmodule (1 : Mat n))

/-- The Frobenius inner product on real skew-symmetric matrices. -/
local instance skewInner (n : ℕ) : InnerProductSpace ℝ (Skew n) := skewInnerProductSpace n

theorem inner_skew_eq_entry_sum {n : ℕ} (K L : Skew n) :
    inner ℝ K L = ∑ i, ∑ j, K.val i j * L.val i j := rfl

theorem inner_skew_eq_trace {n : ℕ} (K L : Skew n) :
    inner ℝ K L = Matrix.trace (K.val.transpose * L.val) :=
  inner_matrix_eq_trace K.val L.val

theorem norm_matrix_sq_eq_entry_sum {n : ℕ} (X : Mat n) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matrix_eq_entry_sum]
  simp only [pow_two]

theorem norm_skew_sq_eq_entry_sum {n : ℕ} (K : Skew n) :
    ‖K‖ ^ 2 = ∑ i, ∑ j, (K.val i j) ^ 2 :=
  norm_matrix_sq_eq_entry_sum K.val

theorem norm_skew_eq_sqrt_entry_sum {n : ℕ} (K : Skew n) :
    ‖K‖ = Real.sqrt (∑ i, ∑ j, (K.val i j) ^ 2) := by
  rw [← norm_skew_sq_eq_entry_sum]
  exact (Real.sqrt_sq (norm_nonneg K)).symm

end NumStability.HDP.Geometry.SpecialOrthogonal.FrobeniusInnerProduct
