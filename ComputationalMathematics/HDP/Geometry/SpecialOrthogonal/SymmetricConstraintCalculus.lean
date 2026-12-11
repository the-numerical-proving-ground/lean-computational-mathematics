import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalConstraintCalculus
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Actual symmetric-codomain orthogonality constraint

The Frobenius constraint takes values in the existing self-adjoint submodule.
Its actual strict derivative is smooth and has the explicit continuous linear
right inverse S ↦ (1/2) A S at each orthogonal A, in every finite dimension.
No tangent-space, implicit-manifold, Ricci or concentration assertion is made.
-/
noncomputable section
open scoped ContDiff
namespace NumStability.HDP.Geometry.SpecialOrthogonal.SymmetricConstraintCalculus
open OrthogonalLinearization OrthogonalConstraintCalculus
/-- The Frobenius normed ring structure on real `n × n` matrices. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- The Frobenius normed real algebra structure on real `n × n` matrices. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra

/-- The existing self-adjoint submodule at the identity is exactly symmetry. -/
abbrev Sym (n : ℕ) := ↥(selfAdjointMatricesSubmodule (1 : Mat n))

theorem mem_sym_iff {n : ℕ} (S : Mat n) :
    S ∈ selfAdjointMatricesSubmodule (1 : Mat n) ↔ S.transpose = S := by
  simp [mem_selfAdjointMatricesSubmodule, Matrix.IsSelfAdjoint, Matrix.IsAdjointPair]

/-- The actual linear projection to symmetric matrices. -/
def symmetrize (n : ℕ) : Mat n →ₗ[ℝ] Sym n :=
  ((1 / 2 : ℝ) • (LinearMap.id +
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap)).codRestrict
      (selfAdjointMatricesSubmodule (1 : Mat n)) (by
        intro X
        apply (mem_sym_iff _).mpr
        ext i j
        change (1 / 2 : ℝ) * (X j i + X i j) = (1 / 2 : ℝ) * (X i j + X j i)
        ring)

@[simp] theorem symmetrize_apply {n : ℕ} (X : Mat n) :
    (symmetrize n X).val = (1 / 2 : ℝ) • (X + X.transpose) := rfl

theorem symmetrize_of_symmetric {n : ℕ} (X : Mat n) (hX : X.transpose = X) :
    (symmetrize n X).val = X := by
  rw [symmetrize_apply, hX]
  ext i j
  change (1 / 2 : ℝ) * (X i j + X i j) = X i j
  ring

/-- The continuous symmetric projection inherits the same Frobenius norm. -/
def symmetrizeCLM (n : ℕ) : Mat n →L[ℝ] Sym n :=
  (symmetrize n).toContinuousLinearMap

/-- The genuine constraint, with values in the symmetric submodule. -/
def symmetricConstraint {n : ℕ} (B : Mat n) : Sym n :=
  symmetrizeCLM n (B.transpose * B)

@[simp] theorem symmetricConstraint_val {n : ℕ} (B : Mat n) :
    (symmetricConstraint B).val = B.transpose * B := by
  exact symmetrize_of_symmetric _ (Matrix.isSymm_transpose_mul_self B)

/-- The strict derivative into its actual symmetric codomain. -/
theorem hasStrictFDerivAt_symmetricConstraint {n : ℕ} (A : Mat n) :
    HasStrictFDerivAt symmetricConstraint
      ((symmetrizeCLM n).comp (orthogonalityLinearization A).toContinuousLinearMap) A :=
  (symmetrizeCLM n).hasStrictFDerivAt.comp A
    (hasStrictFDerivAt_orthogonalityConstraint A)

/-- Smoothness into the actual symmetric codomain. -/
theorem contDiff_symmetricConstraint (n : ℕ) :
    ContDiff ℝ ∞ (symmetricConstraint : Mat n → Sym n) :=
  (symmetrizeCLM n).contDiff.comp (contDiff_orthogonalityConstraint n)

/-- The explicit continuous linear right inverse at an orthogonal matrix. -/
def symmetricRightInverse {n : ℕ} (A : Mat n) : Sym n →L[ℝ] Mat n :=
  ((1 / 2 : ℝ) • (LinearMap.mulLeft ℝ A).comp
    (selfAdjointMatricesSubmodule (1 : Mat n)).subtype).toContinuousLinearMap

@[simp] theorem symmetricRightInverse_apply {n : ℕ} (A : Mat n) (S : Sym n) :
    symmetricRightInverse A S = (1 / 2 : ℝ) • (A * S.val) := rfl

/-- The computed derivative has this right inverse at every actual orthogonal A. -/
theorem symmetric_derivative_rightInverse {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.RightInverse (symmetricRightInverse A)
      ((symmetrizeCLM n).comp (orthogonalityLinearization A).toContinuousLinearMap) := by
  intro S
  apply Subtype.ext
  change (symmetrize n (orthogonalityLinearization A
    ((1 / 2 : ℝ) • (A * S.val)))).val = S.val
  rw [symmetric_preimage A hA S.val ((mem_sym_iff _).mp S.property)]
  exact symmetrize_of_symmetric _ ((mem_sym_iff _).mp S.property)

theorem symmetric_derivative_surjective {n : ℕ} (A : Mat n)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Surjective
      ((symmetrizeCLM n).comp (orthogonalityLinearization A).toContinuousLinearMap) :=
  (symmetric_derivative_rightInverse A hA).surjective

end NumStability.HDP.Geometry.SpecialOrthogonal.SymmetricConstraintCalculus
