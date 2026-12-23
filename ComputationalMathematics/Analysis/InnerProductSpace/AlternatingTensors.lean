/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import ComputationalMathematics.Analysis.InnerProductSpace.TensorGramDeterminants
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Norms of alternating tensors

For an orthonormal family, the pure tensors indexed by permutations are
orthonormal in the product Hilbert structure. Consequently the existing
`MultilinearMap.alternatization` of `PiTensorProduct.tprod` has norm
`sqrt (Nat.factorial (Fintype.card ι))`. Multiplication by the inverse square root gives
norm one. The finite index type may be empty; no dimension or arity lower
bound is assumed.

All tensor norm and inner-product structures are the explicitly named
product Hilbert structures, selected only locally in this module.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PiTensorProduct

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Additive group with the norm induced by the tensor product pairing. -/
local instance localAlternatingTensorsNormedAddCommGroupComplex : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) :=
  productNormedAddCommGroup
/-- Seminormed group underlying the product norm on the tensor space. -/
local instance localAlternatingTensorsSeminormedAddCommGroupComplex : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) :=
  productSeminormedAddCommGroup
/-- Inner product on tensors obtained by multiplying the factor inner products. -/
local instance localAlternatingTensorsInnerProductSpaceComplex : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) :=
  productInnerProductSpace
/-- Scalar norm compatibility for the tensor product norm. -/
local instance localAlternatingTensorsNormedSpaceComplex : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) :=
  productNormedSpace

omit [DecidableEq ι] in
/-- Distinct permutations of an orthonormal family give orthonormal pure
tensors in the actual product Hilbert tensor quotient. -/
theorem orthonormal_permuted_tprod {x : ι → H} (hx : Orthonormal ℂ x) :
    Orthonormal ℂ (fun σ : Equiv.Perm ι => tprod ℂ (fun i => x (σ i))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro σ τ
  rw [inner_tprod]
  simp_rw [orthonormal_iff_ite.mp hx]
  by_cases h : σ = τ
  · subst τ
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The self inner product of the unnormalized alternatization is the number
of permutations, since an orthonormal family's Gram determinant is one. -/
theorem inner_alternatization_tprod_self {x : ι → H} (hx : Orthonormal ℂ x) :
    inner ℂ (MultilinearMap.alternatization (tprod ℂ) x)
      (MultilinearMap.alternatization (tprod ℂ) x) = (Nat.factorial (Fintype.card ι) : ℂ) := by
  have hGram : (fun i j => inner ℂ (x i) (x j)) = (1 : Matrix ι ι ℂ) := by
    ext i j
    simpa only [Matrix.one_apply] using orthonormal_iff_ite.mp hx i j
  rw [inner_alternatization_tprod_eq_factorial_det, hGram, Matrix.det_one, mul_one]

/-- The norm of the existing alternatization of the tensor multilinear
map, for any finite orthonormal family. -/
theorem norm_alternatization_tprod {x : ι → H} (hx : Orthonormal ℂ x) :
    ‖MultilinearMap.alternatization (tprod ℂ) x‖ =
      Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ) := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_alternatization_tprod_self hx]
  simp

/-- Inverse-square-root-factorial normalization makes the alternatization
of an orthonormal family a unit tensor. This includes the internal empty
family, whose pure tensor is the scalar unit. -/
theorem norm_normalized_alternatization_tprod {x : ι → H} (hx : Orthonormal ℂ x) :
    ‖(((Real.sqrt (Nat.factorial (Fintype.card ι) : ℝ))⁻¹ : ℝ) : ℂ) •
        MultilinearMap.alternatization (tprod ℂ) x‖ = 1 := by
  have hpos : (0 : ℝ) < Nat.factorial (Fintype.card ι) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  rw [norm_smul, norm_alternatization_tprod hx]
  simp [Real.sqrt_ne_zero'.mpr hpos, abs_of_nonneg (Real.sqrt_nonneg _)]

end PiTensorProduct
