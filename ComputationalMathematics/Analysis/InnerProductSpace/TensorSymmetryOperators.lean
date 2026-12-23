/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.SymmetryOperators
import ComputationalMathematics.Analysis.InnerProductSpace.TensorGramDeterminants
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorInnerProducts
import ComputationalMathematics.Analysis.Matrix.PermanentStar
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Hermitian symmetry operators on the tensor Hilbert space

The two prescribed tensor averages are Hermitian on the entire fixed
product Hilbert quotient. Their pairings on elementary tensors are the
inverse-factorial cross-Gram determinant and permanent. Conjugate
transposition and tensor spanning extend these identities to all vectors,
so the algebraic idempotents are actual symmetric projections.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Matrix
namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) := productNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- Pairing the actual alternating average with a pure tensor gives the scaled determinant. -/
theorem inner_tensorAntisymmetrizer_tprod (x y : ι → H) :
    inner ℂ (tensorAntisymmetrizer ι H (tprod ℂ x)) (tprod ℂ y) =
      (Nat.factorial (Fintype.card ι) : ℂ)⁻¹ *
        Matrix.det (fun i j => inner ℂ (x i) (y j)) := by
  rw [tensorAntisymmetrizer_tprod]
  change inner ℂ
    (((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
      (((((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
        MultilinearMap.alternatization (tprod ℂ) x)) (tprod ℂ y) = _
  rw [smul_smul, factorialNormalization_mul_self, inner_smul_left,
    inner_alternatization_tprod_eq_det]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Pairing the actual symmetric average with a pure tensor gives the scaled permanent. -/
theorem inner_tensorSymmetrizer_tprod (x y : ι → H) :
    inner ℂ (tensorSymmetrizer ι H (tprod ℂ x)) (tprod ℂ y) =
      (Nat.factorial (Fintype.card ι) : ℂ)⁻¹ *
        Matrix.permanent (fun i j => inner ℂ (x i) (y j)) := by
  rw [tensorSymmetrizer_tprod_average, inner_smul_left,
    inner_sum_permuted_tprod_tprod_eq_permanent]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The alternating average has the Hermitian pairing identity on every elementary tensor pair. -/
theorem tensorAntisymmetrizer_inner_tprod (x y : ι → H) :
    inner ℂ (tensorAntisymmetrizer ι H (tprod ℂ x)) (tprod ℂ y) =
      inner ℂ (tprod ℂ x) (tensorAntisymmetrizer ι H (tprod ℂ y)) := by
  have hg : (fun i j => inner ℂ (y i) (x j)) =
      (fun i j => inner ℂ (x i) (y j))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply, inner_conj_symm]
  rw [inner_tensorAntisymmetrizer_tprod]
  conv_rhs => rw [← inner_conj_symm, inner_tensorAntisymmetrizer_tprod, hg,
    Matrix.det_conjTranspose]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The symmetric average has the Hermitian pairing identity on every elementary tensor pair. -/
theorem tensorSymmetrizer_inner_tprod (x y : ι → H) :
    inner ℂ (tensorSymmetrizer ι H (tprod ℂ x)) (tprod ℂ y) =
      inner ℂ (tprod ℂ x) (tensorSymmetrizer ι H (tprod ℂ y)) := by
  have hg : (fun i j => inner ℂ (y i) (x j)) =
      (fun i j => inner ℂ (x i) (y j))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply, inner_conj_symm]
  rw [inner_tensorSymmetrizer_tprod]
  conv_rhs => rw [← inner_conj_symm, inner_tensorSymmetrizer_tprod, hg,
    Matrix.permanent_conjTranspose]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The actual alternating operator is Hermitian on all vectors of the tensor quotient. -/
theorem tensorAntisymmetrizer_isSymmetric : (tensorAntisymmetrizer ι H).IsSymmetric := by
  intro z
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    intro w
    induction w using PiTensorProduct.induction_on with
    | smul_tprod d y => simp only [map_smul, inner_smul_left, inner_smul_right,
        tensorAntisymmetrizer_inner_tprod]
    | add w v hw hv => simp only [map_add, inner_add_right, hw, hv]
  | add z w hz hw =>
    intro v
    simp only [map_add, inner_add_left, hz v, hw v]

set_option backward.isDefEq.respectTransparency false in
/-- The actual symmetric operator is Hermitian on all vectors of the tensor quotient. -/
theorem tensorSymmetrizer_isSymmetric : (tensorSymmetrizer ι H).IsSymmetric := by
  intro z
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    intro w
    induction w using PiTensorProduct.induction_on with
    | smul_tprod d y => simp only [map_smul, inner_smul_left, inner_smul_right,
        tensorSymmetrizer_inner_tprod]
    | add w v hw hv => simp only [map_add, inner_add_right, hw, hv]
  | add z w hz hw =>
    intro v
    simp only [map_add, inner_add_left, hz v, hw v]

set_option backward.isDefEq.respectTransparency false in
/-- Idempotence and the actual Hermitian form make the alternating operator an orthoprojector. -/
theorem tensorAntisymmetrizer_isSymmetricProjection :
    (tensorAntisymmetrizer ι H).IsSymmetricProjection :=
  ⟨tensorAntisymmetrizer_idempotent, tensorAntisymmetrizer_isSymmetric⟩

set_option backward.isDefEq.respectTransparency false in
/-- Idempotence and the actual Hermitian form make the symmetric operator an orthoprojector. -/
theorem tensorSymmetrizer_isSymmetricProjection :
    (tensorSymmetrizer ι H).IsSymmetricProjection :=
  ⟨tensorSymmetrizer_idempotent, tensorSymmetrizer_isSymmetric⟩

end PiTensorProduct
