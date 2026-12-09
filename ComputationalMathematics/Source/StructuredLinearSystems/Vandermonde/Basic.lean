/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Coprime.Lemmas
import ComputationalMathematics.Analysis.MatrixNorms.Hadamard
import ComputationalMathematics.Algorithms.LU.TridiagonalCond
import Mathlib.Topology.Basic

namespace NumStability

open scoped BigOperators Topology
open Filter

/-! # Vandermonde systems

Canonical source-correspondence owner for the Vandermonde-system
development.

This module records the exact algebraic core : the column-node
orientation, nonsingularity, Lagrange cardinal functions,
22.2, 22.3, and 22.8, and their polynomial/recurrence objects. Citation-only
condition estimates and the rounded factor analyses remain explicit source
obligations.  The exact Stage-I/II factors below are produced from the loops;
no final solve or error inequality is stored as a domain field.
-/

section Vandermonde

variable {n : ℕ}

/-- the Vandermonde matrix whose columns
are indexed by the nodes and whose rows are powers.  Mathlib's Vandermonde
matrix uses the transpose orientation, so this is a source-facing adapter. -/
def vandermonde_Vandermonde (alpha : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.transpose (Matrix.vandermonde alpha)

@[simp]
theorem Vandermonde_apply (alpha : Fin n → ℂ) (i j : Fin n) :
    vandermonde_Vandermonde alpha i j = alpha j ^ (i : ℕ) := by
  rfl

/-- The source Vandermonde determinant is nonzero exactly when the nodes are
distinct.  This closes the precise nonsingularity prose immediately after
-/
theorem vandermonde_det_ne_zero_iff {alpha : Fin n → ℂ} :
    (vandermonde_Vandermonde alpha).det ≠ 0 ↔ Function.Injective alpha := by
  simpa [vandermonde_Vandermonde, Matrix.det_transpose] using
    (Matrix.det_vandermonde_ne_zero_iff (v := alpha))

/-- evaluated rather than represented as a polynomial: the
`i`th Lagrange cardinal function. -/
noncomputable def LagrangeValue
    (alpha : Fin n → ℂ) (i : Fin n) (x : ℂ) : ℂ :=
  ∏ k : Fin n, if k = i then 1 else (x - alpha k) / (alpha i - alpha k)

/--  at its own interpolation node. -/
theorem lagrangeValue_self
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) (i : Fin n) :
    LagrangeValue alpha i (alpha i) = 1 := by
  unfold LagrangeValue
  apply Finset.prod_eq_one
  intro k _hk
  by_cases hki : k = i
  · simp [hki]
  · have hne : alpha i - alpha k ≠ 0 := by
      exact sub_ne_zero.mpr (halpha.ne (Ne.symm hki))
    simp [hki, hne]

/--  vanishes at every other interpolation node. -/
theorem lagrangeValue_other
    {alpha : Fin n → ℂ} (i j : Fin n) (hji : j ≠ i) :
    LagrangeValue alpha i (alpha j) = 0 := by
  unfold LagrangeValue
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [hji]

/-- Cardinal form of. -/
theorem lagrangeValue_node
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) (i j : Fin n) :
    LagrangeValue alpha i (alpha j) = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    simp [lagrangeValue_self halpha]
  · simp [hji, lagrangeValue_other i j hji]

/-- stage I: the monic master
polynomial formed by successively adjoining all interpolation nodes. -/
noncomputable def masterPolynomial
    (alpha : Fin n → ℂ) : Polynomial ℂ :=
  ∏ k : Fin n, (Polynomial.X - Polynomial.C (alpha k))

/-- stage II: synthetic division of
the master polynomial by the factor belonging to node `i`. -/
noncomputable def syntheticQuotient
    (alpha : Fin n → ℂ) (i : Fin n) : Polynomial ℂ :=
  masterPolynomial alpha /ₘ
    (Polynomial.X - Polynomial.C (alpha i))

/-- The synthetic quotient is exactly the product with factor `i` removed. -/
theorem syntheticQuotient_eq_prod_erase
    (alpha : Fin n → ℂ) (i : Fin n) :
    syntheticQuotient alpha i =
      ∏ k ∈ (Finset.univ.erase i),
        (Polynomial.X - Polynomial.C (alpha k)) := by
  unfold syntheticQuotient masterPolynomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact Polynomial.mul_divByMonic_cancel_left _
    (Polynomial.monic_X_sub_C (alpha i))

/-- The exact denominator used to normalize the row produced for node `i`. -/
noncomputable def vandermondeDenominator
    (alpha : Fin n → ℂ) (i : Fin n) : ℂ :=
  (syntheticQuotient alpha i).eval (alpha i)

/-- Distinct nodes make every normalization denominator in the algorithm
nonzero. -/
theorem denominator_ne_zero
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) (i : Fin n) :
    vandermondeDenominator alpha i ≠ 0 := by
  rw [vandermondeDenominator,
    syntheticQuotient_eq_prod_erase]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  apply sub_ne_zero.mpr
  exact halpha.ne (Ne.symm (Finset.ne_of_mem_erase hk))

/-- The quotient evaluated at a different node vanishes. -/
theorem syntheticQuotient_eval_other
    (alpha : Fin n → ℂ) (i j : Fin n) (hji : j ≠ i) :
    (syntheticQuotient alpha i).eval (alpha j) = 0 := by
  rw [syntheticQuotient_eq_prod_erase]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  simp

/-- Multiset of interpolation nodes with node `i` omitted. -/
noncomputable def NodesExcept
    (alpha : Fin n → ℂ) (i : Fin n) : Multiset ℂ :=
  (Finset.univ.erase i).val.map alpha

/-- The elementary symmetric function appearing in. -/
noncomputable def ElementarySymmetricExcept
    (alpha : Fin n → ℂ) (i : Fin n) (r : ℕ) : ℂ :=
  (NodesExcept alpha i).esymm r

/-- Vieta coefficient formula for the synthetic quotient. -/
theorem syntheticQuotient_coeff
    (alpha : Fin n → ℂ) (i j : Fin n) :
    (syntheticQuotient alpha i).coeff (j : ℕ) =
      (-1) ^ (n - 1 - (j : ℕ)) *
        ElementarySymmetricExcept alpha i (n - 1 - (j : ℕ)) := by
  rw [syntheticQuotient_eq_prod_erase]
  have hcard : (NodesExcept alpha i).card = n - 1 := by
    simp [NodesExcept]
  have hj : (j : ℕ) ≤ (NodesExcept alpha i).card := by
    rw [hcard]
    omega
  have hv := Multiset.prod_X_sub_C_coeff (NodesExcept alpha i) hj
  rw [hcard] at hv
  simpa [NodesExcept, ElementarySymmetricExcept] using! hv

/-- Product form of the normalization denominator in. -/
theorem denominator_eq_prod
    (alpha : Fin n → ℂ) (i : Fin n) :
    vandermondeDenominator alpha i =
      ∏ k ∈ Finset.univ.erase i, (alpha i - alpha k) := by
  rw [vandermondeDenominator,
    syntheticQuotient_eq_prod_erase]
  simp [Polynomial.eval_prod]

/-- The two-stage: form the master polynomial, apply
synthetic division for each node, and normalize the quotient coefficients.
Rows are indexed by nodes and columns by powers, matching `V⁻¹`. -/
noncomputable def vandermondePrinted
    (alpha : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦
    (syntheticQuotient alpha i).coeff (j : ℕ) /
      vandermondeDenominator alpha i

/-- --417: the explicit inverse
entry in terms of an elementary symmetric function.  Our `n × n` convention
corresponds to the source's indices `0,...,n-1`. -/
theorem inverse_entry
    (alpha : Fin n → ℂ) (i j : Fin n) :
    vandermondePrinted alpha i j =
      ((-1) ^ (n - 1 - (j : ℕ)) *
        ElementarySymmetricExcept alpha i (n - 1 - (j : ℕ))) /
      (∏ k ∈ Finset.univ.erase i, (alpha i - alpha k)) := by
  rw [vandermondePrinted,
    syntheticQuotient_coeff,
    denominator_eq_prod]

/-- Norm of an elementary symmetric function is bounded by the corresponding
elementary symmetric function of the norms. -/
theorem norm_esymm_le (s : Multiset ℂ) (r : ℕ) :
    ‖s.esymm r‖ ≤ (s.map norm).esymm r := by
  have hnormprod : ∀ t : Multiset ℂ, ‖t.prod‖ = (t.map norm).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons a t ih => simp [ih]
  unfold Multiset.esymm
  calc
    ‖((s.powersetCard r).map Multiset.prod).sum‖ ≤
        (((s.powersetCard r).map Multiset.prod).map norm).sum :=
      norm_multiset_sum_le _
    _ = ((((s.map norm).powersetCard r).map Multiset.prod).sum) := by
      rw [Multiset.powersetCard_map]
      simp only [Multiset.map_map]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro t _ht
      exact hnormprod t

/-- Sum of all elementary symmetric functions equals the product of `1+x`. -/
theorem sum_esymm_eq_prod_one_add (s : Multiset ℝ) :
    (∑ r : Fin (s.card + 1), s.esymm (r : ℕ)) =
      (s.map fun x ↦ 1 + x).prod := by
  have h := congrArg (Polynomial.eval (1 : ℝ))
    (Multiset.prod_X_add_C_eq_sum_esymm s)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_multiset_prod,
    ← Fin.sum_univ_eq_sum_range,
    Multiset.map_map] using h.symm

/-- The synthetic quotient has degree below the matrix dimension. -/
theorem syntheticQuotient_natDegree_lt
    (alpha : Fin n → ℂ) (i : Fin n) :
    (syntheticQuotient alpha i).natDegree < n := by
  unfold syntheticQuotient
  rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C (alpha i)),
    show (masterPolynomial alpha).natDegree = n by
      unfold masterPolynomial
      rw [Polynomial.natDegree_prod_of_monic]
      · simp
      · intro k _hk
        exact Polynomial.monic_X_sub_C (alpha k),
    Polynomial.natDegree_X_sub_C]
  exact Nat.sub_lt (Fin.pos i) Nat.zero_lt_one

/-- The Mahler measure of a synthetic quotient is the product occurring in
the lower estimate of. -/
theorem syntheticQuotient_mahlerMeasure
    (alpha : Fin n → ℂ) (i : Fin n) :
    (syntheticQuotient alpha i).mahlerMeasure =
      ∏ k ∈ Finset.univ.erase i, max 1 ‖alpha k‖ := by
  rw [syntheticQuotient_eq_prod_erase]
  induction Finset.univ.erase i using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
      simp only [Finset.prod_insert hks, Polynomial.mahlerMeasure_mul,
        Polynomial.mahlerMeasure_X_sub_C, ih]

/-- The sum of the coefficient norms of a synthetic quotient is bounded below
by its Mahler-measure product. -/
theorem syntheticQuotient_coeff_norm_sum_lower
    (alpha : Fin n → ℂ) (i : Fin n) :
    (∏ k ∈ Finset.univ.erase i, max 1 ‖alpha k‖) ≤
      ∑ j : Fin n, ‖(syntheticQuotient alpha i).coeff j‖ := by
  let q := syntheticQuotient alpha i
  have hdegree : q.degree < (n : WithBot ℕ) := by
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast syntheticQuotient_natDegree_lt alpha i)
  calc
    (∏ k ∈ Finset.univ.erase i, max 1 ‖alpha k‖) = q.mahlerMeasure := by
      symm
      exact syntheticQuotient_mahlerMeasure alpha i
    _ ≤ q.sum (fun _ a ↦ ‖a‖) := Polynomial.mahlerMeasure_le_sum_norm_coeff q
    _ = ∑ j : Fin n, ‖q.coeff j‖ := by
      symm
      exact Polynomial.sum_fin (fun (_ : ℕ) (a : ℂ) ↦ ‖a‖) (by simp) hdegree

/-- Vieta's formula bounds the coefficient one-norm of a synthetic quotient
by the product occurring in the upper estimate of. -/
theorem syntheticQuotient_coeff_norm_sum_upper
    (alpha : Fin n → ℂ) (i : Fin n) :
    (∑ j : Fin n, ‖(syntheticQuotient alpha i).coeff j‖) ≤
      ∏ k ∈ Finset.univ.erase i, (1 + ‖alpha k‖) := by
  let s := NodesExcept alpha i
  have hpoint (j : Fin n) :
      ‖(syntheticQuotient alpha i).coeff j‖ ≤
        (s.map norm).esymm (n - 1 - (j : ℕ)) := by
    rw [syntheticQuotient_coeff]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_esymm_le s (n - 1 - (j : ℕ))
  calc
    (∑ j : Fin n, ‖(syntheticQuotient alpha i).coeff j‖) ≤
        ∑ j : Fin n, (s.map norm).esymm (n - 1 - (j : ℕ)) :=
      Finset.sum_le_sum fun j _hj ↦ hpoint j
    _ = ∑ r : Fin n, (s.map norm).esymm (r : ℕ) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      apply Finset.sum_congr rfl
      intro j _hj
      simp [Fin.revPerm]
      congr 1
      omega
    _ = (s.map (fun z ↦ 1 + ‖z‖)).prod := by
      have h := sum_esymm_eq_prod_one_add (s.map norm)
      have hcard : (s.map norm).card + 1 = n := by
        have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Fin.pos i)
        simp [s, NodesExcept, Nat.sub_add_cancel hn]
      rw [hcard] at h
      simpa [Multiset.map_map] using h
    _ = ∏ k ∈ Finset.univ.erase i, (1 + ‖alpha k‖) := by
      simp only [s, NodesExcept, Multiset.map_map]
      exact Finset.prod_map_val (Finset.univ.erase i) (fun k ↦ 1 + ‖alpha k‖)

/-- The rowwise lower product in the. -/
noncomputable def lowerRow
    (alpha : Fin n → ℂ) (i : Fin n) : ℝ :=
  (∏ k ∈ Finset.univ.erase i, max 1 ‖alpha k‖) /
    (∏ k ∈ Finset.univ.erase i, ‖alpha i - alpha k‖)

/-- The rowwise upper product in the. -/
noncomputable def upperRow
    (alpha : Fin n → ℂ) (i : Fin n) : ℝ :=
  (∏ k ∈ Finset.univ.erase i, (1 + ‖alpha k‖)) /
    (∏ k ∈ Finset.univ.erase i, ‖alpha i - alpha k‖)

theorem lowerRow_nonneg
    (alpha : Fin n → ℂ) (i : Fin n) :
    0 ≤ lowerRow alpha i := by
  unfold lowerRow
  positivity

theorem upperRow_nonneg
    (alpha : Fin n → ℂ) (i : Fin n) :
    0 ≤ upperRow alpha i := by
  unfold upperRow
  positivity

/-- The absolute row sum of the printed inverse is the coefficient one-norm
divided by the product of node separations. -/
theorem printed_row_norm_eq
    (alpha : Fin n → ℂ) (i : Fin n) :
    (∑ j : Fin n, ‖vandermondePrinted alpha i j‖) =
      (∑ j : Fin n,
          ‖(syntheticQuotient alpha i).coeff j‖) /
        (∏ k ∈ Finset.univ.erase i, ‖alpha i - alpha k‖) := by
  simp only [vandermondePrinted, norm_div]
  rw [Finset.sum_div, denominator_eq_prod]
  simp

/-- Pointwise lower half of. -/
theorem row_lower
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) (i : Fin n) :
    lowerRow alpha i ≤
      ∑ j : Fin n, ‖vandermondePrinted alpha i j‖ := by
  rw [printed_row_norm_eq]
  unfold lowerRow
  have hden : 0 < ∏ k ∈ Finset.univ.erase i, ‖alpha i - alpha k‖ := by
    apply Finset.prod_pos
    intro k hk
    exact norm_pos_iff.mpr <| sub_ne_zero.mpr <|
      halpha.ne (Ne.symm (Finset.ne_of_mem_erase hk))
  exact (div_le_div_iff_of_pos_right hden).mpr
    (syntheticQuotient_coeff_norm_sum_lower alpha i)

/-- Pointwise upper half of. -/
theorem row_upper
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) (i : Fin n) :
    (∑ j : Fin n, ‖vandermondePrinted alpha i j‖) ≤
      upperRow alpha i := by
  rw [printed_row_norm_eq]
  unfold upperRow
  have hden : 0 < ∏ k ∈ Finset.univ.erase i, ‖alpha i - alpha k‖ := by
    apply Finset.prod_pos
    intro k hk
    exact norm_pos_iff.mpr <| sub_ne_zero.mpr <|
      halpha.ne (Ne.symm (Finset.ne_of_mem_erase hk))
  exact (div_le_div_iff_of_pos_right hden).mpr
    (syntheticQuotient_coeff_norm_sum_upper alpha i)

/-- The maximum lower product in. -/
noncomputable def vandermondeLowerBound (alpha : Fin n → ℂ) : ℝ :=
  ((Finset.univ.sup
    (fun i : Fin n ↦ Real.toNNReal (lowerRow alpha i)) : NNReal) : ℝ)

/-- The maximum upper product in. -/
noncomputable def vandermondeUpperBound (alpha : Fin n → ℂ) : ℝ :=
  ((Finset.univ.sup
    (fun i : Fin n ↦ Real.toNNReal (upperRow alpha i)) : NNReal) : ℝ)

/-- the exact two-sided infinity-norm
bound for the inverse produced by. -/
theorem inverseVandermonde_infNorm_bounds
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) :
    vandermondeLowerBound alpha ≤
        complexMatrixInfNorm (vandermondePrinted alpha) ∧
      complexMatrixInfNorm (vandermondePrinted alpha) ≤
        vandermondeUpperBound alpha := by
  constructor
  · unfold vandermondeLowerBound
    let f : Fin n → NNReal :=
      fun i ↦ Real.toNNReal (lowerRow alpha i)
    have hsup : Finset.univ.sup f ≤
        Real.toNNReal (complexMatrixInfNorm (vandermondePrinted alpha)) := by
      apply Finset.sup_le
      intro i _hi
      exact Real.toNNReal_le_toNNReal <|
        (row_lower halpha i).trans
          (complexMatrixInfNorm_row_sum_le (vandermondePrinted alpha) i)
    have hreal : ((Finset.univ.sup f : NNReal) : ℝ) ≤
        ((Real.toNNReal
          (complexMatrixInfNorm (vandermondePrinted alpha)) : NNReal) : ℝ) := by
      exact_mod_cast hsup
    rw [Real.coe_toNNReal _
      (complexMatrixInfNorm_nonneg (vandermondePrinted alpha))] at hreal
    simpa [f] using hreal
  · unfold vandermondeUpperBound
    let f : Fin n → NNReal :=
      fun i ↦ Real.toNNReal (upperRow alpha i)
    apply complexMatrixInfNorm_le_of_row_sum_le (NNReal.coe_nonneg _)
    intro i
    refine (row_upper halpha i).trans ?_
    have hsup : f i ≤ Finset.univ.sup f :=
      Finset.le_sup (s := (Finset.univ : Finset (Fin n))) (f := f)
        (Finset.mem_univ i)
    have hreal : ((f i : NNReal) : ℝ) ≤
        ((Finset.univ.sup f : NNReal) : ℝ) := by
      exact_mod_cast hsup
    rw [Real.coe_toNNReal _ (upperRow_nonneg alpha i)] at hreal
    simpa [f] using hreal

/-- Root-of-unity nodes for row (V7). -/
noncomputable def RootUnityNodes (n : ℕ) (ζ : ℂ) : Fin n → ℂ :=
  fun j ↦ ζ ^ (j : ℕ)

/-- The root-of-unity Vandermonde is exactly the repository Fourier matrix. -/
theorem rootUnityVandermonde_eq_fourier (n : ℕ) (ζ : ℂ) :
    vandermonde_Vandermonde (RootUnityNodes n ζ) =
      complexFourierVandermondeMatrix n ζ := by
  ext i j
  change (ζ ^ (j : ℕ)) ^ (i : ℕ) = ζ ^ ((i : ℕ) * (j : ℕ))
  calc
    (ζ ^ (j : ℕ)) ^ (i : ℕ) = ζ ^ ((j : ℕ) * (i : ℕ)) := (pow_mul _ _ _).symm
    _ = ζ ^ ((i : ℕ) * (j : ℕ)) := by rw [Nat.mul_comm]

/-- Explicit inverse candidate for the root-of-unity Vandermonde. -/
noncomputable def RootUnityInverse (n : ℕ) (ζ : ℂ) : CMatrix n n :=
  fun i j ↦ (n : ℂ)⁻¹ *
    complexMatrixAdjoint (complexFourierVandermondeMatrix n ζ) i j

/-- The explicit Fourier inverse is a left inverse. -/
theorem rootUnityInverse_mul_vandermonde
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    complexCMatrixAsMatrix (RootUnityInverse n ζ) *
        vandermonde_Vandermonde (RootUnityNodes n ζ) = 1 := by
  rw [rootUnityVandermonde_eq_fourier]
  have hH := complexFourierVandermonde_isComplexHadamard_of_isPrimitiveRoot hn hζ
  have hgram := hH.conjTranspose_mul_self
  change (((n : ℂ)⁻¹) •
      (complexCMatrixAsMatrix (complexFourierVandermondeMatrix n ζ)).conjTranspose) *
        complexCMatrixAsMatrix (complexFourierVandermondeMatrix n ζ) = 1
  rw [Matrix.smul_mul, hgram, smul_smul]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp [hnC]

/--  (V7): the Euclidean condition product of the roots-of-unity
Vandermonde and its explicit inverse is exactly one. -/
theorem v7_kappa2
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    complexMatrixOp2 (vandermonde_Vandermonde (RootUnityNodes n ζ)) *
      complexMatrixOp2 (RootUnityInverse n ζ) = 1 := by
  have hH := complexFourierVandermonde_isComplexHadamard_of_isPrimitiveRoot hn hζ
  rw [rootUnityVandermonde_eq_fourier,
    hH.complexMatrixOp2_eq_sqrt hn]
  have hinv : RootUnityInverse n ζ =
      (((n : ℂ)⁻¹) •
        (complexMatrixAdjoint (complexFourierVandermondeMatrix n ζ) :
          Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rfl
  rw [hinv]
  rw [complexMatrixOp2_smul, complexMatrixOp2_adjoint_eq,
    hH.complexMatrixOp2_eq_sqrt hn]
  have hnorm : ‖((n : ℂ)⁻¹)‖ = ((n : ℝ)⁻¹) := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hnorm]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hsqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hnR]
  nlinarith

/-- Each row computed by is the corresponding cardinal
polynomial at every node. -/
theorem printed_cardinal
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) (i j : Fin n) :
    ∑ k : Fin n,
        vandermondePrinted alpha i k * alpha j ^ (k : ℕ) =
      if j = i then 1 else 0 := by
  let q := syntheticQuotient alpha i
  let d := vandermondeDenominator alpha i
  have heval : q.eval (alpha j) = ∑ k : Fin n, q.coeff (k : ℕ) * alpha j ^ (k : ℕ) := by
    rw [Polynomial.eval_eq_sum_range'
      (syntheticQuotient_natDegree_lt alpha i),
      ← Fin.sum_univ_eq_sum_range]
  have hd : d ≠ 0 := denominator_ne_zero halpha i
  rw [show (∑ k : Fin n,
        vandermondePrinted alpha i k * alpha j ^ (k : ℕ)) = q.eval (alpha j) / d by
      rw [heval]
      simp_rw [vandermondePrinted, q, d, div_mul_eq_mul_div]
      simp [div_eq_mul_inv, Finset.sum_mul]]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    change d / d = 1
    exact div_self hd
  · rw [ite_eq_right hji, syntheticQuotient_eval_other alpha i j hji,
      zero_div]

/-- End-to-end exact correctness of the path. -/
theorem printed_leftInverse
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) :
    vandermondePrinted alpha * vandermonde_Vandermonde alpha = 1 := by
  ext i j
  simpa [Matrix.mul_apply, vandermonde_Vandermonde, eq_comm] using!
    printed_cardinal halpha i j

/-- Exact mathematical output specification of. The analysis's
two-stage floating-point implementation is deliberately not identified with
this noncomputable inverse. -/
noncomputable def outputSpec
    (alpha : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (vandermonde_Vandermonde alpha)⁻¹

/-- The exact output specification associated with is a right
inverse for distinct nodes.  This does not model the printed execution path. -/
theorem outputSpec_rightInverse
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) :
    vandermonde_Vandermonde alpha * outputSpec alpha = 1 := by
  apply Matrix.mul_nonsing_inv
  rw [isUnit_iff_ne_zero]
  exact vandermonde_det_ne_zero_iff.mpr halpha

/-- The exact output specification associated with is also a
left inverse for distinct nodes.  This does not model the printed execution path. -/
theorem outputSpec_leftInverse
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) :
    outputSpec alpha * vandermonde_Vandermonde alpha = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [isUnit_iff_ne_zero]
  exact vandermonde_det_ne_zero_iff.mpr halpha

/-- The path agrees with the inverse output
specification for distinct nodes. -/
theorem printed_eq_outputSpec
    {alpha : Fin n → ℂ} (halpha : Function.Injective alpha) :
    vandermondePrinted alpha = outputSpec alpha := by
  calc
    vandermondePrinted alpha =
        vandermondePrinted alpha * 1 := by simp
    _ = vandermondePrinted alpha *
        (vandermonde_Vandermonde alpha * outputSpec alpha) := by
          rw [outputSpec_rightInverse halpha]
    _ = (vandermondePrinted alpha * vandermonde_Vandermonde alpha) *
        outputSpec alpha := by rw [Matrix.mul_assoc]
    _ = outputSpec alpha := by
      rw [printed_leftInverse halpha, one_mul]

/-- the symbolic `5 × 5`
confluent Vandermonde matrix with multiplicities three at `alpha₀` and two at
`alpha₁`.  Successive confluent columns are derivatives of the preceding
monomial column. -/
def ConfluentExample (alpha₀ alpha₁ : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  ![![1, 0, 0, 1, 0],
    ![alpha₀, 1, 0, alpha₁, 1],
    ![alpha₀ ^ 2, 2 * alpha₀, 2, alpha₁ ^ 2, 2 * alpha₁],
    ![alpha₀ ^ 3, 3 * alpha₀ ^ 2, 6 * alpha₀,
      alpha₁ ^ 3, 3 * alpha₁ ^ 2],
    ![alpha₀ ^ 4, 4 * alpha₀ ^ 3, 12 * alpha₀ ^ 2,
      alpha₁ ^ 4, 4 * alpha₁ ^ 3]]

/-- Determinant of the symbolic confluent. -/
theorem confluentExample_det (alpha₀ alpha₁ : ℂ) :
    (ConfluentExample alpha₀ alpha₁).det =
      2 * (alpha₁ - alpha₀) ^ 6 := by
  simp [ConfluentExample, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.succAbove]
  ring

/-- The transpose in the prose after the relation is nonsingular exactly when its
two nonconfluent nodes are distinct. -/
theorem confluentExample_transpose_det_ne_zero_iff
    (alpha₀ alpha₁ : ℂ) :
    (ConfluentExample alpha₀ alpha₁).transpose.det ≠ 0 ↔
      alpha₀ ≠ alpha₁ := by
  rw [Matrix.det_transpose, confluentExample_det]
  constructor
  · intro h hEq
    apply h
    simp [hEq]
  · intro h
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (sub_ne_zero.mpr h.symm))

/-- General Hermite uniqueness behind the precise prose following.
If all derivatives below the assigned multiplicity vanish at distinct nodes,
a polynomial of degree below the total multiplicity is zero. -/
theorem confluent_polynomial_unique
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (multiplicity : ι → ℕ) (alpha : ι → ℂ)
    (halpha : Function.Injective alpha) (p : Polynomial ℂ)
    (hdegree : p.natDegree < ∑ i, multiplicity i)
    (hvanish : ∀ (i : ι) (r : ℕ), r < multiplicity i →
      (Polynomial.derivative^[r] p).eval (alpha i) = 0) :
    p = 0 := by
  by_contra hp
  have hmultiplicity : ∀ i,
      multiplicity i ≤ p.rootMultiplicity (alpha i) := by
    intro i
    cases hmi : multiplicity i with
    | zero => simp
    | succ m =>
        exact Nat.succ_le_iff.mpr
          (Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative
            (n := m) hp (fun r hr ↦ hvanish i r (by
              rw [hmi]
              exact Nat.lt_succ_of_le hr)))
  have hprod :
      (∏ i, (Polynomial.X - Polynomial.C (alpha i)) ^ multiplicity i) ∣ p := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact (Polynomial.pairwise_coprime_X_sub_C halpha hij).pow
    · intro i
      exact (pow_dvd_pow _ (hmultiplicity i)).trans
        (p.pow_rootMultiplicity_dvd (alpha i))
  have hprodDegree :
      (∏ i, (Polynomial.X - Polynomial.C (alpha i)) ^ multiplicity i).natDegree =
        ∑ i, multiplicity i := by
    rw [Polynomial.natDegree_prod_of_monic]
    · simp
    · intro i _hi
      exact (Polynomial.monic_X_sub_C (alpha i)).pow (multiplicity i)
  have hle := Polynomial.natDegree_le_of_dvd hprod hp
  rw [hprodDegree] at hle
  exact (not_lt_of_ge hle) hdegree

/-- A confluent column records a node and a derivative order below that node's
multiplicity. -/
abbrev ConfluentSlot {ι : Type*} (multiplicity : ι → ℕ) :=
  Σ i, Fin (multiplicity i)

/-- Canonical finite enumeration of all confluent columns. -/
noncomputable def ConfluentSlotEquivFin
    {ι : Type*} [Fintype ι] (multiplicity : ι → ℕ) :
    ConfluentSlot multiplicity ≃
      Fin (Fintype.card (ConfluentSlot multiplicity)) :=
  Fintype.equivFin _

/-- Polynomial of degree below `N` whose coefficient vector is `x`. -/
noncomputable def CoefficientPolynomial {N : ℕ}
    (x : Fin N → ℂ) : Polynomial ℂ :=
  ((Polynomial.degreeLTEquiv ℂ N).symm x : Polynomial.degreeLT ℂ N).1

/-- Derivative evaluation of the coefficient polynomial is the corresponding
finite linear combination of differentiated monomials. -/
theorem CoefficientPolynomial_iterateDerivative_eval {N : ℕ}
    (x : Fin N → ℂ) (r : ℕ) (a : ℂ) :
    (Polynomial.derivative^[r] (CoefficientPolynomial x)).eval a =
      ∑ k : Fin N, x k *
        (Polynomial.derivative^[r] (Polynomial.X ^ (k : ℕ))).eval a := by
  unfold CoefficientPolynomial Polynomial.degreeLTEquiv
  change (Polynomial.derivative^[r]
    (∑ k : Fin N, Polynomial.monomial (k : ℕ) (x k))).eval a = _
  rw [Polynomial.iterate_derivative_sum]
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]

/-- General confluent Vandermonde matrix from the prose following.
Rows are monomial degrees and columns are enumerated node/derivative slots. -/
noncomputable def ConfluentVandermonde
    {ι : Type*} [Fintype ι] (multiplicity : ι → ℕ) (alpha : ι → ℂ) :
    Matrix
      (Fin (Fintype.card (ConfluentSlot multiplicity)))
      (Fin (Fintype.card (ConfluentSlot multiplicity))) ℂ :=
  fun degree column ↦
    let slot := (ConfluentSlotEquivFin multiplicity).symm column
    (Polynomial.derivative^[slot.2.val]
      (Polynomial.X ^ degree.val)).eval (alpha slot.1)

/-- A coordinate of the transposed confluent matrix-vector product is exactly
the requested derivative evaluation of the coefficient polynomial. -/
theorem confluentVandermonde_transpose_mulVec_apply
    {ι : Type*} [Fintype ι] (multiplicity : ι → ℕ) (alpha : ι → ℂ)
    (x : Fin (Fintype.card (ConfluentSlot multiplicity)) → ℂ)
    (slot : ConfluentSlot multiplicity) :
    (ConfluentVandermonde multiplicity alpha).transpose.mulVec x
        (ConfluentSlotEquivFin multiplicity slot) =
      (Polynomial.derivative^[slot.2.val]
        (CoefficientPolynomial x)).eval (alpha slot.1) := by
  rw [CoefficientPolynomial_iterateDerivative_eval]
  simp only [ConfluentVandermonde, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  rw [Equiv.symm_apply_apply]
  simp [mul_comm]

/-- General nonsingularity claim following: distinct nonconfluent nodes
make the transpose of the confluent Vandermonde matrix injective. -/
theorem confluentVandermonde_transpose_mulVec_injective
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (multiplicity : ι → ℕ) (alpha : ι → ℂ)
    (halpha : Function.Injective alpha) :
    Function.Injective
      (ConfluentVandermonde multiplicity alpha).transpose.mulVec := by
  intro x y hxy
  let z := x - y
  have hz :
      (ConfluentVandermonde multiplicity alpha).transpose.mulVec z = 0 := by
    simp [z, Matrix.mulVec_sub, hxy]
  let p := CoefficientPolynomial z
  have hpzero : p = 0 := by
    by_cases hp : p = 0
    · exact hp
    apply confluent_polynomial_unique multiplicity alpha halpha p
    · have hpDegree : p.natDegree <
          Fintype.card (ConfluentSlot multiplicity) := by
        apply (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
        exact Polynomial.mem_degreeLT.mp
          (((Polynomial.degreeLTEquiv ℂ
            (Fintype.card (ConfluentSlot multiplicity))).symm z).property)
      simpa [ConfluentSlot] using hpDegree
    · intro i r hr
      let slot : ConfluentSlot multiplicity := ⟨i, ⟨r, hr⟩⟩
      have hcoord := congrFun hz (ConfluentSlotEquivFin multiplicity slot)
      simpa [p, slot] using
        (confluentVandermonde_transpose_mulVec_apply
          multiplicity alpha z slot).symm.trans hcoord
  have hzzero : z = 0 := by
    have hsubtype :
        (Polynomial.degreeLTEquiv ℂ
          (Fintype.card (ConfluentSlot multiplicity))).symm z = 0 := by
      apply Subtype.ext
      exact hpzero
    have himage := congrArg
      (Polynomial.degreeLTEquiv ℂ
        (Fintype.card (ConfluentSlot multiplicity))) hsubtype
    simpa using himage
  exact sub_eq_zero.mp hzzero

/-- Determinantal form of the general nonsingularity prose following. -/
theorem confluentVandermonde_transpose_det_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (multiplicity : ι → ℕ) (alpha : ι → ℂ)
    (halpha : Function.Injective alpha) :
    (ConfluentVandermonde multiplicity alpha).transpose.det ≠ 0 := by
  have hunit : IsUnit
      (ConfluentVandermonde multiplicity alpha).transpose :=
    Matrix.mulVec_injective_iff_isUnit.mp
      (confluentVandermonde_transpose_mulVec_injective
        multiplicity alpha halpha)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

end Vandermonde

section VandermondeLike

/-- repeated nodes occur in contiguous
blocks.  This is an explicit source assumption on the input ordering. -/
def ContiguousNodes {N : ℕ} (alpha : Fin N → ℂ) : Prop :=
  ∀ i j : Fin N, i < j → alpha i = alpha j →
    ∀ k : Fin N, i ≤ k → k ≤ j → alpha k = alpha i

/-- Direct form of. -/
theorem contiguousNodes_eq_of_equal_endpoints {N : ℕ} {alpha : Fin N → ℂ}
    (h : ContiguousNodes alpha)
    {i j k : Fin N} (hij : i < j) (hα : alpha i = alpha j)
    (hik : i ≤ k) (hkj : k ≤ j) :
    alpha k = alpha i :=
  h i j hij hα k hik hkj

/-- the, the Newton divided-difference form. -/
noncomputable def NewtonPolynomial {N : ℕ}
    (alpha c : Fin N → ℂ) : Polynomial ℂ :=
  ∑ i : Fin N, Polynomial.C (c i) *
    ∏ j ∈ Finset.Iio i, (Polynomial.X - Polynomial.C (alpha j))

/--  evaluated at an arbitrary point. -/
theorem newtonPolynomial_eval_eq_product_sum {N : ℕ} (alpha c : Fin N → ℂ) (x : ℂ) :
    (NewtonPolynomial alpha c).eval x =
      ∑ i : Fin N, c i * ∏ j ∈ Finset.Iio i, (x - alpha j) := by
  simp [NewtonPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_prod]

/-- One scalar branch of the confluent divided-difference recurrence.
The derivative datum is already the derivative of the required order. -/
noncomputable def DividedDifferenceStep
    (left right alphaLeft alphaRight derivativeDatum : ℂ) (order : ℕ) : ℂ :=
  if alphaRight = alphaLeft then
    derivativeDatum / (Nat.factorial order : ℂ)
  else
    (right - left) / (alphaRight - alphaLeft)

/-- Distinct-node branch of. -/
theorem vandermondeDistinct
    {left right alphaLeft alphaRight derivativeDatum : ℂ} {order : ℕ}
    (h : alphaRight ≠ alphaLeft) :
    DividedDifferenceStep left right alphaLeft alphaRight
        derivativeDatum order =
      (right - left) / (alphaRight - alphaLeft) := by
  simp [DividedDifferenceStep, h]

/-- Confluent derivative branch of. -/
theorem vandermondeEqual
    (left right alpha derivativeDatum : ℂ) (order : ℕ) :
    DividedDifferenceStep left right alpha alpha derivativeDatum order =
      derivativeDatum / (Nat.factorial order : ℂ) := by
  simp [DividedDifferenceStep]

/-- Polynomial version of the nested multiplication in the relation.
The list is in source order `(alpha_k,c_k),...,(alpha_n,c_n)`. -/
noncomputable def NewtonPolynomialNest : List (ℂ × ℂ) → Polynomial ℂ
  | [] => 0
  | (alpha, c) :: rest =>
      Polynomial.C c +
        (Polynomial.X - Polynomial.C alpha) * NewtonPolynomialNest rest

/-- the terminal nested polynomial is constant. -/
theorem vandermondePolynomial (alpha c : ℂ) :
    NewtonPolynomialNest [(alpha, c)] = Polynomial.C c := by
  simp [NewtonPolynomialNest]

/-- as an equality of polynomials. -/
@[simp]
theorem vandermonde_polynomial (alpha c : ℂ) (rest : List (ℂ × ℂ)) :
    NewtonPolynomialNest ((alpha, c) :: rest) =
      (Polynomial.X - Polynomial.C alpha) *
          NewtonPolynomialNest rest + Polynomial.C c := by
  simp [NewtonPolynomialNest, add_comm]

/-- basis expansion used in. -/
noncomputable def BasisExpansion {N : ℕ}
    (p : Fin N → Polynomial ℂ) (a : Fin N → ℂ) : Polynomial ℂ :=
  ∑ j : Fin N, Polynomial.C (a j) * p j

/--  evaluated at a point. -/
theorem vandermondeEval {N : ℕ}
    (p : Fin N → Polynomial ℂ) (a : Fin N → ℂ) (x : ℂ) :
    (BasisExpansion p a).eval x =
      ∑ j : Fin N, a j * (p j).eval x := by
  simp [BasisExpansion, Polynomial.eval_finsetSum]

/-- a polynomial family satisfying the three-term
recurrence.  Natural-number indices keep the mathematical recurrence separate
from a later finite implementation. -/
def ThreeTermRecurrence
    (theta beta gamma : ℕ → ℂ) (p : ℕ → Polynomial ℂ) : Prop :=
  p 0 = 1 ∧
    p 1 = Polynomial.C (theta 0) * (Polynomial.X - Polynomial.C (beta 0)) ∧
    ∀ j : ℕ,
      p (j + 2) =
        Polynomial.C (theta (j + 1)) *
            (Polynomial.X - Polynomial.C (beta (j + 1))) * p (j + 1) -
          Polynomial.C (gamma (j + 1)) * p j

/-- The exact-arithmetic polynomial sequence generated by arbitrary coefficients
in the recurrence. -/
noncomputable def PolynomialSequence
    (theta beta gamma : ℕ → ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.C (theta 0) *
      (Polynomial.X - Polynomial.C (beta 0))
  | j + 2 =>
      Polynomial.C (theta (j + 1)) *
          (Polynomial.X - Polynomial.C (beta (j + 1))) *
        PolynomialSequence theta beta gamma (j + 1) -
      Polynomial.C (gamma (j + 1)) *
        PolynomialSequence theta beta gamma j

/-- Every generated family satisfies the exact three-term recurrence. -/
theorem PolynomialSequence_recurrence
    (theta beta gamma : ℕ → ℂ) :
    ThreeTermRecurrence theta beta gamma
      (PolynomialSequence theta beta gamma) := by
  refine ⟨rfl, rfl, ?_⟩
  intro j
  rfl

/-- A recurrence whose parameters preserve the value one has `p_j(1)=1` for
all `j`.  This is the normalization note attached to the Legendre row of
-/
theorem PolynomialSequence_eval_one_of_preserved
    (theta beta gamma : ℕ → ℂ)
    (hzero : theta 0 * (1 - beta 0) = 1)
    (hstep : ∀ j : ℕ,
      theta (j + 1) * (1 - beta (j + 1)) - gamma (j + 1) = 1) :
    ∀ j : ℕ,
      (PolynomialSequence theta beta gamma j).eval 1 = 1 := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => simp [PolynomialSequence]
  | one => simpa [PolynomialSequence] using hzero
  | more j hj hj1 =>
      simp only [PolynomialSequence, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hj1, hj]
      simpa using hstep j

/-! ### Monomial basis -/

/-- Monomial recurrence with no lower-degree correction. -/
def MonomialTheta (_j : ℕ) : ℂ := 1
def MonomialBeta (_j : ℕ) : ℂ := 0
def MonomialGamma (_j : ℕ) : ℂ := 0

/-- The monomial parameters in satisfy. -/
theorem vandermondeFactorizationMonomial :
    ThreeTermRecurrence
      MonomialTheta MonomialBeta MonomialGamma
      (PolynomialSequence
        MonomialTheta MonomialBeta MonomialGamma) :=
  PolynomialSequence_recurrence _ _ _

/-! ### Orthogonal bases with zero shift -/

/-- Chebyshev recurrence with a separate initial coefficient. -/
def ChebyshevTheta : ℕ → ℂ
  | 0 => 1
  | _j + 1 => 2
def ChebyshevBeta (_j : ℕ) : ℂ := 0
def ChebyshevGamma : ℕ → ℂ
  | 0 => 0
  | _j + 1 => 1

/-- The Chebyshev parameters in satisfy. -/
theorem chebyshev :
    ThreeTermRecurrence
      ChebyshevTheta ChebyshevBeta ChebyshevGamma
      (PolynomialSequence
        ChebyshevTheta ChebyshevBeta ChebyshevGamma) :=
  PolynomialSequence_recurrence _ _ _

/-- Physicists' Hermite recurrence. -/
def HermiteTheta (_j : ℕ) : ℂ := 2
def HermiteBeta (_j : ℕ) : ℂ := 0
def HermiteGamma (j : ℕ) : ℂ := 2 * j

/-- The Hermite parameters in satisfy. -/
theorem hermite :
    ThreeTermRecurrence
      HermiteTheta HermiteBeta HermiteGamma
      (PolynomialSequence
        HermiteTheta HermiteBeta HermiteGamma) :=
  PolynomialSequence_recurrence _ _ _

/-- Legendre recurrence in the normalization `p_j(1) = 1`. -/
noncomputable def LegendreTheta (j : ℕ) : ℂ :=
  ((2 : ℂ) * j + 1) / (j + 1)
def LegendreBeta (_j : ℕ) : ℂ := 0
noncomputable def LegendreGamma (j : ℕ) : ℂ :=
  (j : ℂ) / (j + 1)

/-- The Legendre parameters in satisfy. -/
theorem legendre :
    ThreeTermRecurrence
      LegendreTheta LegendreBeta LegendreGamma
      (PolynomialSequence
        LegendreTheta LegendreBeta LegendreGamma) :=
  PolynomialSequence_recurrence _ _ _

/-- Legendre normalization: `p_j(1)=1`. -/
theorem legendre_eval_one (j : ℕ) :
    (PolynomialSequence
      LegendreTheta LegendreBeta LegendreGamma j).eval 1 = 1 := by
  apply PolynomialSequence_eval_one_of_preserved
  · simp [LegendreTheta, LegendreBeta]
  · intro k
    have hk2 : (2 + (k : ℂ)) ≠ 0 := by
      rw [show (2 : ℂ) + (k : ℂ) = ((k + 2 : ℕ) : ℂ) by
        norm_num
        ring]
      exact_mod_cast Nat.succ_ne_zero (k + 1)
    norm_num [LegendreTheta, LegendreBeta,
      LegendreGamma] at *
    have hden : (k : ℂ) + 1 + 1 ≠ 0 := by
      intro h
      apply hk2
      calc
        (2 : ℂ) + k = k + 1 + 1 := by ring
        _ = 0 := h
    field_simp [hden]
    ring

/-! ### Orthogonal basis with a degree-dependent shift -/

/-- Laguerre recurrence with a degree-dependent shift. -/
noncomputable def LaguerreTheta (j : ℕ) : ℂ :=
  -1 / (j + 1)
def LaguerreBeta (j : ℕ) : ℂ :=
  2 * j + 1
noncomputable def LaguerreGamma (j : ℕ) : ℂ :=
  (j : ℂ) / (j + 1)

/-- The Laguerre parameters in satisfy. -/
theorem laguerre :
    ThreeTermRecurrence
      LaguerreTheta LaguerreBeta LaguerreGamma
      (PolynomialSequence
        LaguerreTheta LaguerreBeta LaguerreGamma) :=
  PolynomialSequence_recurrence _ _ _

/-- The nonzero-`theta` side condition following holds for every row
of. -/
theorem theta_ne_zero :
    (∀ j, MonomialTheta j ≠ 0) ∧
    (∀ j, ChebyshevTheta j ≠ 0) ∧
    (∀ j, LegendreTheta j ≠ 0) ∧
    (∀ j, HermiteTheta j ≠ 0) ∧
    (∀ j, LaguerreTheta j ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    norm_num [MonomialTheta]
  · intro j
    cases j <;> norm_num [ChebyshevTheta]
  · intro j
    unfold LegendreTheta
    apply div_ne_zero
    · exact_mod_cast Nat.succ_ne_zero (2 * j)
    · exact_mod_cast Nat.succ_ne_zero j
  · intro j
    norm_num [HermiteTheta]
  · intro j
    unfold LaguerreTheta
    apply div_ne_zero
    · norm_num
    · exact_mod_cast Nat.succ_ne_zero j

/-- Polynomial state underlying the reverse Clenshaw loop.  The two returned
polynomials are the consecutive states `b_j,b_{j+1}`. -/
noncomputable def ClenshawPolynomialAux
    (theta beta gamma : ℕ → ℂ) : ℕ → List ℂ → Polynomial ℂ × Polynomial ℂ
  | _j, [] => (0, 0)
  | j, a :: as =>
      let next := ClenshawPolynomialAux theta beta gamma (j + 1) as
      (Polynomial.C a +
          Polynomial.C (theta j) * (Polynomial.X - Polynomial.C (beta j)) * next.1 -
          Polynomial.C (gamma (j + 1)) * next.2,
        next.1)

/-- Exact polynomial computed by the scalar part of. -/
noncomputable def ClenshawPolynomial
    (theta beta gamma : ℕ → ℂ) (a : List ℂ) : Polynomial ℂ :=
  (ClenshawPolynomialAux theta beta gamma 0 a).1

/-- The normalized derivative state of the printed extended Clenshaw loop.
Index `i` stores the `i`th derivative divided by `i!`; the final scaling in
 restores ordinary derivatives. -/
noncomputable def ClenshawJetAux
    (theta beta gamma : ℕ → ℂ) (x : ℂ) :
    ℕ → List ℂ → (ℕ → ℂ) × (ℕ → ℂ)
  | _j, [] => (0, 0)
  | j, a :: as =>
      let next := ClenshawJetAux theta beta gamma x (j + 1) as
      (fun i ↦
        theta j * ((x - beta j) * next.1 i +
          if i = 0 then 0 else next.1 (i - 1)) -
        gamma (j + 1) * next.2 i + if i = 0 then a else 0,
       next.1)

/-- The actual outputs of after its final factorial scaling. -/
noncomputable def clenshawJetDerivative
    (theta beta gamma : ℕ → ℂ) (a : List ℂ) (x : ℂ) (i : ℕ) : ℂ :=
  (Nat.factorial i : ℂ) *
    (ClenshawJetAux theta beta gamma x 0 a).1 i

/-- Multiplication by a linear factor shifts Taylor coefficients exactly as
used by the inner derivative loop of. -/
theorem taylor_linear_mul_coeff
    (x beta : ℂ) (q : Polynomial ℂ) (i : ℕ) :
    (Polynomial.taylor x ((Polynomial.X - Polynomial.C beta) * q)).coeff i =
      (x - beta) * (Polynomial.taylor x q).coeff i +
        if i = 0 then 0 else (Polynomial.taylor x q).coeff (i - 1) := by
  rcases i with _ | i
  · simp [Polynomial.taylor_mul]
  · rw [Polynomial.taylor_mul]
    rw [show Polynomial.taylor x (Polynomial.X - Polynomial.C beta) =
        Polynomial.X + Polynomial.C (x - beta) by
      simp only [map_sub, Polynomial.taylor_X, Polynomial.taylor_C]
      ring]
    rw [add_mul]
    simp [Polynomial.coeff_add, Polynomial.coeff_X_mul]
    rw [sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    ring

/-- The numerical jet loop is the Taylor-coefficient loop of the polynomial
Clenshaw state. -/
theorem clenshawJetAux_eq_taylor_coeff
    (theta beta gamma : ℕ → ℂ) (x : ℂ) (j : ℕ) (a : List ℂ) (i : ℕ) :
    (ClenshawJetAux theta beta gamma x j a).1 i =
        (Polynomial.taylor x
          (ClenshawPolynomialAux theta beta gamma j a).1).coeff i ∧
      (ClenshawJetAux theta beta gamma x j a).2 i =
        (Polynomial.taylor x
          (ClenshawPolynomialAux theta beta gamma j a).2).coeff i := by
  induction a generalizing j i with
  | nil => simp [ClenshawJetAux, ClenshawPolynomialAux]
  | cons a as ih =>
      have hnext := ih (j + 1) i
      constructor
      · simp only [ClenshawJetAux, ClenshawPolynomialAux]
        rw [map_sub, map_add]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.taylor_C]
        rw [show Polynomial.taylor x
              (Polynomial.C (theta j) * (Polynomial.X - Polynomial.C (beta j)) *
                (ClenshawPolynomialAux theta beta gamma (j + 1) as).1) =
              Polynomial.C (theta j) * Polynomial.taylor x
                ((Polynomial.X - Polynomial.C (beta j)) *
                  (ClenshawPolynomialAux theta beta gamma (j + 1) as).1) by
              simp [Polynomial.taylor_mul]
              ring_nf]
        rw [show Polynomial.taylor x
              (Polynomial.C (gamma (j + 1)) *
                (ClenshawPolynomialAux theta beta gamma (j + 1) as).2) =
              Polynomial.C (gamma (j + 1)) * Polynomial.taylor x
                (ClenshawPolynomialAux theta beta gamma (j + 1) as).2 by
              simp [Polynomial.taylor_mul]]
        simp only [Polynomial.coeff_C_mul]
        rw [taylor_linear_mul_coeff]
        by_cases hi : i = 0
        · subst i
          rw [← hnext.1, ← hnext.2]
          simp
          ring
        · have hprev := ih (j + 1) (i - 1)
          rw [← hnext.1, ← hnext.2, ← hprev.1]
          simp [Polynomial.coeff_C, hi]
      · simpa [ClenshawJetAux, ClenshawPolynomialAux] using hnext.1

/-- A list-indexed polynomial expansion in the recurrence basis. -/
noncomputable def IndexedBasisSum
    (p : ℕ → Polynomial ℂ) : ℕ → List ℂ → Polynomial ℂ
  | _j, [] => 0
  | j, a :: as => Polynomial.C a * p j + IndexedBasisSum p (j + 1) as

/-- General Clenshaw invariant for a tail beginning at a positive index. -/
theorem clenshawPolynomialAux_invariant
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (j : ℕ) (hj : 1 ≤ j) (a : List ℂ) :
    p j * (ClenshawPolynomialAux theta beta gamma j a).1 -
        Polynomial.C (gamma j) * p (j - 1) *
          (ClenshawPolynomialAux theta beta gamma j a).2 =
      IndexedBasisSum p j a := by
  induction a generalizing j with
  | nil => simp [ClenshawPolynomialAux, IndexedBasisSum]
  | cons a as ih =>
      have hrec : p (j + 1) =
          Polynomial.C (theta j) *
              (Polynomial.X - Polynomial.C (beta j)) * p j -
            Polynomial.C (gamma j) * p (j - 1) := by
        cases j with
        | zero => omega
        | succ j =>
            simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hp.2.2 j
      have htail := ih (j + 1) (by omega)
      have htail' :
          p (j + 1) *
                (ClenshawPolynomialAux theta beta gamma (j + 1) as).1 -
              Polynomial.C (gamma (j + 1)) * p j *
                (ClenshawPolynomialAux theta beta gamma (j + 1) as).2 =
            IndexedBasisSum p (j + 1) as := by
        simpa using htail
      simp only [ClenshawPolynomialAux, IndexedBasisSum]
      calc
        p j *
              (Polynomial.C a +
                Polynomial.C (theta j) *
                    (Polynomial.X - Polynomial.C (beta j)) *
                      (ClenshawPolynomialAux theta beta gamma (j + 1) as).1 -
                Polynomial.C (gamma (j + 1)) *
                  (ClenshawPolynomialAux theta beta gamma (j + 1) as).2) -
            Polynomial.C (gamma j) * p (j - 1) *
              (ClenshawPolynomialAux theta beta gamma (j + 1) as).1 =
          Polynomial.C a * p j +
            (Polynomial.C (theta j) *
                  (Polynomial.X - Polynomial.C (beta j)) * p j -
                Polynomial.C (gamma j) * p (j - 1)) *
              (ClenshawPolynomialAux theta beta gamma (j + 1) as).1 -
            Polynomial.C (gamma (j + 1)) * p j *
              (ClenshawPolynomialAux theta beta gamma (j + 1) as).2 := by
            ring
        _ = Polynomial.C a * p j +
              (p (j + 1) *
                  (ClenshawPolynomialAux theta beta gamma (j + 1) as).1 -
                Polynomial.C (gamma (j + 1)) * p j *
                  (ClenshawPolynomialAux theta beta gamma (j + 1) as).2) := by
            rw [hrec]
            ring
        _ = Polynomial.C a * p j + IndexedBasisSum p (j + 1) as := by
            rw [htail']

/-- The scalar reverse loop computes the represented basis polynomial. -/
theorem clenshawPolynomial_correct
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p) (a : List ℂ) :
    ClenshawPolynomial theta beta gamma a =
      IndexedBasisSum p 0 a := by
  cases a with
  | nil => simp [ClenshawPolynomial, ClenshawPolynomialAux,
      IndexedBasisSum]
  | cons a as =>
      have htail := clenshawPolynomialAux_invariant hp 1 (by omega) as
      have htail' :
          (Polynomial.C (theta 0) *
                (Polynomial.X - Polynomial.C (beta 0))) *
              (ClenshawPolynomialAux theta beta gamma 1 as).1 -
            Polynomial.C (gamma 1) *
              (ClenshawPolynomialAux theta beta gamma 1 as).2 =
          IndexedBasisSum p 1 as := by
        simpa [hp.1, hp.2.1] using htail
      simp only [ClenshawPolynomial, ClenshawPolynomialAux,
        IndexedBasisSum]
      rw [hp.1]
      rw [← htail']
      ring

/-- End-to-end exact correctness of the printed extended Clenshaw recurrence:
its `i`th output is the ordinary `i`th derivative of the represented
polynomial at `x`. -/
theorem vandermondeCorrect
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (a : List ℂ) (x : ℂ) (i : ℕ) :
    clenshawJetDerivative theta beta gamma a x i =
      ((Polynomial.derivative^[i]) (IndexedBasisSum p 0 a)).eval x := by
  unfold clenshawJetDerivative
  rw [(clenshawJetAux_eq_taylor_coeff theta beta gamma x 0 a i).1]
  rw [Polynomial.taylor_coeff]
  change (Nat.factorial i : ℂ) *
      (Polynomial.hasseDeriv i
        (ClenshawPolynomial theta beta gamma a)).eval x = _
  rw [clenshawPolynomial_correct hp]
  have hfun := Polynomial.factorial_smul_hasseDeriv (R := ℂ) (k := i)
  have hpoly := congrFun hfun (IndexedBasisSum p 0 a)
  have heval := congrArg (Polynomial.eval x) hpoly
  simpa [nsmul_eq_mul] using heval

/-- Synthesis of a finitely supported coefficient vector in the polynomial
basis `p`. -/
noncomputable def BasisSynthesis (p : ℕ → Polynomial ℂ) :
    (ℕ →₀ ℂ) →ₗ[ℂ] Polynomial ℂ :=
  (Finsupp.lsum ℂ) fun j ↦
    LinearMap.toSpanSingleton ℂ (Polynomial ℂ) (p j)

/-- Sparse coefficient row for multiplication by `x-alpha`, obtained by
solving the three-term recurrence for `x p_j`. -/
noncomputable def BasisMultiplyRow
    (theta beta gamma : ℕ → ℂ) (alpha : ℂ) (j : ℕ) : ℕ →₀ ℂ :=
  Finsupp.single (j + 1) (theta j)⁻¹ +
    Finsupp.single j (beta j - alpha) +
      if j = 0 then 0 else Finsupp.single (j - 1) (gamma j / theta j)

/-- Linear sparse update used in. -/
noncomputable def BasisMultiply
    (theta beta gamma : ℕ → ℂ) (alpha : ℂ) :
    (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  (Finsupp.lsum ℂ) fun j ↦
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ)
      (BasisMultiplyRow theta beta gamma alpha j)

/-- Coordinate formula for multiplication by `x - alpha` in the recurrence
basis.  This is the coefficient-level form of the relation. -/
theorem basisMultiply_apply (theta beta gamma : ℕ → ℂ) (alpha : ℂ)
    (b : ℕ →₀ ℂ) (r : ℕ) :
    BasisMultiply theta beta gamma alpha b r =
      (if r = 0 then 0 else b (r - 1) / theta (r - 1)) +
        (beta r - alpha) * b r +
        (gamma (r + 1) / theta (r + 1)) * b (r + 1) := by
  classical
  induction b using Finsupp.induction with
  | zero => simp [BasisMultiply]
  | single_add a z b haz hz ih =>
      rw [map_add]
      simp only [Finsupp.add_apply]
      rw [ih]
      simp [BasisMultiply, BasisMultiplyRow]
      simp only [Finsupp.single_apply]
      by_cases hr : r = 0
      · subst r
        cases a with
        | zero => (simp; ring)
        | succ a =>
            cases a with
            | zero => (simp; ring)
            | succ a => simp
      · by_cases hprev : a + 1 = r
        · have har : a = r - 1 := by omega
          have hne : a ≠ r := by omega
          have hsub : a - 1 ≠ r := by omega
          have hnext : a ≠ r + 1 := by omega
          have hrr : r - 1 ≠ r := by omega
          have hone : r - 1 + 1 = r := by omega
          have hsubsub : r - 1 - 1 ≠ r := by omega
          simp [hr, har, hrr]
          rw [ite_eq_left hone]
          by_cases hzero : r - 1 = 0
          · rw [ite_eq_left hzero]
            simp
            ring
          · rw [ite_eq_right hzero, Finsupp.single_eq_of_ne hsubsub.symm]
            ring
        · by_cases hdiag : a = r
          · have hsub : a - 1 ≠ r := by omega
            have hprev' : a ≠ r - 1 := by omega
            have hnext : a ≠ r + 1 := by omega
            have hrr : r ≠ r - 1 := by omega
            simp [hr, hdiag, hrr]
            ring
          · by_cases hnext : a = r + 1
            · have ha0 : a ≠ 0 := by omega
              have hsub : a - 1 = r := by omega
              have hprev' : a ≠ r - 1 := by omega
              have htwo : r + 1 + 1 ≠ r := by omega
              have hfar : r + 1 ≠ r - 1 := by omega
              simp [hr, hnext, htwo, hfar]
              ring
            · have hsub : a - 1 ≠ r := by omega
              have hprev' : a ≠ r - 1 := by omega
              by_cases ha0 : a = 0
              · subst a
                have hzero : 0 ≠ r - 1 := hprev'
                simp [hr, hprev, hdiag, hzero]
              · rw [ite_eq_right ha0, Finsupp.single_eq_of_ne hsub.symm]
                simp [hr, hprev, hdiag, hnext, hprev']

/-- One executable Stage-II coefficient step: form `(x-alpha)q+c` from the
coefficient vector of `q`. -/
noncomputable def StageIICoefficientStep
    (theta beta gamma : ℕ → ℂ) (alpha c : ℂ) (b : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  Finsupp.single 0 c + BasisMultiply theta beta gamma alpha b

/-- The sparse multiplication row synthesizes to `(x-alpha)p_j`. -/
theorem basisMultiplyRow_synthesis
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (alpha : ℂ) (j : ℕ) :
    BasisSynthesis p
        (BasisMultiplyRow theta beta gamma alpha j) =
      (Polynomial.X - Polynomial.C alpha) * p j := by
  cases j with
  | zero =>
      simp only [BasisMultiplyRow, ite_eq_left, add_zero]
      rw [map_add]
      simp only [BasisSynthesis, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply]
      rw [hp.1, hp.2.1]
      simp only [Polynomial.smul_eq_C_mul]
      have hC : Polynomial.C (theta 0)⁻¹ * Polynomial.C (theta 0) = 1 := by
        rw [← Polynomial.C_mul]
        simp [htheta 0]
      calc
        Polynomial.C (theta 0)⁻¹ *
              (Polynomial.C (theta 0) *
                (Polynomial.X - Polynomial.C (beta 0))) +
            Polynomial.C (beta 0 - alpha) * 1 =
          (Polynomial.C (theta 0)⁻¹ * Polynomial.C (theta 0)) *
              (Polynomial.X - Polynomial.C (beta 0)) +
            Polynomial.C (beta 0 - alpha) := by ring
        _ = Polynomial.X - Polynomial.C alpha := by rw [hC]; simp
        _ = (Polynomial.X - Polynomial.C alpha) * 1 := by ring
  | succ j =>
      have hrec := hp.2.2 j
      simp only [BasisMultiplyRow, Nat.succ_ne_zero, if_false]
      rw [map_add, map_add]
      simp only [BasisSynthesis, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply]
      rw [hrec]
      simp only [Polynomial.smul_eq_C_mul]
      have hjsub : j + 1 - 1 = j := by omega
      rw [hjsub]
      have hC : Polynomial.C (theta (j + 1))⁻¹ *
          Polynomial.C (theta (j + 1)) = 1 := by
        rw [← Polynomial.C_mul]
        simp [htheta (j + 1)]
      have hdiv : Polynomial.C (gamma (j + 1) / theta (j + 1)) =
          Polynomial.C (gamma (j + 1)) * Polynomial.C (theta (j + 1))⁻¹ := by
        rw [← Polynomial.C_mul]
        rfl
      rw [hdiv]
      calc
        Polynomial.C (theta (j + 1))⁻¹ *
                (Polynomial.C (theta (j + 1)) *
                      (Polynomial.X - Polynomial.C (beta (j + 1))) * p (j + 1) -
                  Polynomial.C (gamma (j + 1)) * p j) +
              Polynomial.C (beta (j + 1) - alpha) * p (j + 1) +
            Polynomial.C (gamma (j + 1)) *
                Polynomial.C (theta (j + 1))⁻¹ * p j =
          (Polynomial.C (theta (j + 1))⁻¹ *
              Polynomial.C (theta (j + 1))) *
                (Polynomial.X - Polynomial.C (beta (j + 1))) * p (j + 1) +
            Polynomial.C (beta (j + 1) - alpha) * p (j + 1) := by ring
        _ = (Polynomial.X - Polynomial.C alpha) * p (j + 1) := by
          rw [hC]
          simp
          ring

/-- Linear multiplication update is correct after basis synthesis. -/
theorem basisMultiply_synthesis
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (alpha : ℂ) (b : ℕ →₀ ℂ) :
    BasisSynthesis p (BasisMultiply theta beta gamma alpha b) =
      (Polynomial.X - Polynomial.C alpha) * BasisSynthesis p b := by
  induction b using Finsupp.induction with
  | zero => simp
  | single_add j a b hja ha0 ih =>
      rw [map_add, map_add, map_add, ih]
      have hsingle :
          BasisMultiply theta beta gamma alpha (Finsupp.single j a) =
            a • BasisMultiplyRow theta beta gamma alpha j := by
        simp [BasisMultiply]
      rw [hsingle, map_smul, basisMultiplyRow_synthesis hp htheta]
      have hsynth :
          BasisSynthesis p (Finsupp.single j a) = a • p j := by
        simp [BasisSynthesis]
      rw [hsynth]
      simp [Polynomial.smul_eq_C_mul, mul_add]
      ring

/-- , compressed into their common exact sparse
coefficient update. -/
theorem stageIICoefficientStep_correct
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (alpha c : ℂ) (b : ℕ →₀ ℂ) :
    BasisSynthesis p
        (StageIICoefficientStep theta beta gamma alpha c b) =
      (Polynomial.X - Polynomial.C alpha) * BasisSynthesis p b +
        Polynomial.C c := by
  rw [StageIICoefficientStep, map_add,
    basisMultiply_synthesis hp htheta]
  simp [BasisSynthesis, hp.1, Polynomial.smul_eq_C_mul, add_comm]

/-- Executable exact Stage II of the algorithm, processing Newton data in
source order by the backward nesting recurrence. -/
noncomputable def stageII
    (theta beta gamma : ℕ → ℂ) : List (ℂ × ℂ) → (ℕ →₀ ℂ)
  | [] => 0
  | (alpha, c) :: rest =>
      StageIICoefficientStep theta beta gamma alpha c
        (stageII theta beta gamma rest)

/-- End-to-end Stage-II invariant: the computed sparse coefficients synthesize
to the nested Newton polynomial. -/
theorem stageII_correct
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (data : List (ℂ × ℂ)) :
    BasisSynthesis p
        (stageII theta beta gamma data) =
      NewtonPolynomialNest data := by
  induction data with
  | nil => simp [stageII, NewtonPolynomialNest]
  | cons ac rest ih =>
      rcases ac with ⟨alpha, c⟩
      rw [stageII,
        stageIICoefficientStep_correct hp htheta, ih]
      simp [NewtonPolynomialNest, add_comm]

/-- Index of the previous saved Stage-I value (`clast`) before row `j` is
processed in. -/
noncomputable def StageILastSaved (alpha : ℕ → ℂ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | j + 1 =>
      if j + 1 ≤ k then k
      else if alpha (j + 1) = alpha (j + 1 - k - 1) then
        StageILastSaved alpha k j
      else j + 1

/-- The saved Stage-I index never moves to the right of the part of the row
already scanned. -/
theorem StageILastSaved_le
    (alpha : ℕ → ℂ) (k j : ℕ) (hkj : k ≤ j) :
    StageILastSaved alpha k j ≤ j := by
  induction j with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkj
      subst k
      rfl
  | succ j ih =>
      simp only [StageILastSaved]
      split_ifs with hle heq
      · exact hkj
      · exact (ih (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle))).trans
          (Nat.le_succ j)
      · exact Nat.le_refl (j + 1)

/-- One full outer sweep of the printed confluent divided-difference Stage I.
The `clast` scan is represented by `StageILastSaved`. -/
noncomputable def stageIStep
    (alpha c : ℕ → ℂ) (k : ℕ) : ℕ → ℂ :=
  fun j ↦
    if j ≤ k then c j
    else if alpha j = alpha (j - k - 1) then
      c j / (k + 1 : ℂ)
    else
      (c j - c (StageILastSaved alpha k (j - 1))) /
        (alpha j - alpha (j - k - 1))

/-- The copied-prefix branch of Stage I. -/
theorem stageIStep_of_le
    (alpha c : ℕ → ℂ) {k j : ℕ} (h : j ≤ k) :
    stageIStep alpha c k j = c j := by
  simp [stageIStep, h]

/-- The confluent branch of Stage I. -/
theorem stageIStep_of_equal
    (alpha c : ℕ → ℂ) {k j : ℕ} (hjk : k < j)
    (hα : alpha j = alpha (j - k - 1)) :
    stageIStep alpha c k j = c j / (k + 1 : ℂ) := by
  simp [stageIStep, Nat.not_le_of_gt hjk, hα]

/-- The ordinary divided-difference branch of Stage I, including the saved
`clast` index of the printed in-place loop. -/
theorem stageIStep_of_distinct
    (alpha c : ℕ → ℂ) {k j : ℕ} (hjk : k < j)
    (hα : alpha j ≠ alpha (j - k - 1)) :
    stageIStep alpha c k j =
      (c j - c (StageILastSaved alpha k (j - 1))) /
        (alpha j - alpha (j - k - 1)) := by
  simp [stageIStep, Nat.not_le_of_gt hjk, hα]

/-- Exact Stage-I states `c^(k)` of. -/
noncomputable def stageI
    (alpha f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => f
  | k + 1 =>
      stageIStep alpha
        (stageI alpha f k) k

/-- actual Stage-I state recurrence. -/
theorem dividedDifferenceStage_succ
    (alpha f : ℕ → ℂ) (k : ℕ) :
    stageI alpha f (k + 1) =
      stageIStep alpha
        (stageI alpha f k) k := rfl

/-- Extend a finite source vector by zero.  This lets the literal
natural-indexed in-place recurrences be reused without adding fictitious
coordinates to a finite matrix factor. -/
def finExtend {N : ℕ} (x : Fin N → ℂ) : ℕ → ℂ :=
  fun j ↦ if h : j < N then x ⟨j, h⟩ else 0

@[simp]
theorem FinExtend_apply {N : ℕ} (x : Fin N → ℂ) (i : Fin N) :
    finExtend x i = x i := by
  simp [finExtend, i.isLt]

theorem FinExtend_add {N : ℕ} (x y : Fin N → ℂ) :
    finExtend (x + y) = finExtend x + finExtend y := by
  funext j
  simp only [finExtend, Pi.add_apply]
  split_ifs <;> simp

theorem FinExtend_smul {N : ℕ} (z : ℂ) (x : Fin N → ℂ) :
    finExtend (z • x) = z • finExtend x := by
  funext j
  simp only [finExtend, Pi.smul_apply]
  split_ifs <;> simp

@[simp]
theorem FinExtend_single {N : ℕ}
    (j : Fin N) (z : ℂ) (m : ℕ) :
    finExtend (Pi.single j z) m = if m = j then z else 0 := by
  by_cases hm : m < N
  · simp [finExtend, hm, Pi.single_apply, Fin.ext_iff]
  · have hmj : m ≠ (j : ℕ) := by omega
    simp [finExtend, hm, hmj]

theorem stageIStep_add
    (alpha c d : ℕ → ℂ) (k : ℕ) :
    stageIStep alpha (c + d) k =
      stageIStep alpha c k +
        stageIStep alpha d k := by
  funext j
  simp only [stageIStep, Pi.add_apply]
  split_ifs <;> ring

theorem stageIStep_smul
    (alpha c : ℕ → ℂ) (z : ℂ) (k : ℕ) :
    stageIStep alpha (z • c) k =
      z • stageIStep alpha c k := by
  funext j
  simp only [stageIStep, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The actual `k`th Stage-I sweep, as a linear map on the finite source
vector.  Its definition calls the same confluent/ordinary branch graph as
the printed in-place implementation. -/
noncomputable def StageILowerLinear {N : ℕ}
    (alpha : Fin N → ℂ) (k : ℕ) :
    (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun c := fun i ↦
    stageIStep
      (finExtend alpha) (finExtend c) k i
  map_add' c d := by
    rw [FinExtend_add,
      stageIStep_add]
    rfl
  map_smul' z c := by
    rw [FinExtend_smul,
      stageIStep_smul]
    rfl

/-- The finite lower factor `L_k` produced from the actual Stage-I sweep. -/
noncomputable def StageILowerFactor {N : ℕ}
    (alpha : Fin N → ℂ) (k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toMatrix' (StageILowerLinear alpha k)

/-- The factor acts exactly as the printed Stage-I sweep. -/
@[simp]
theorem stageILowerFactor_mulVec {N : ℕ}
    (alpha c : Fin N → ℂ) (k : ℕ) :
    (StageILowerFactor alpha k).mulVec c =
      fun i : Fin N ↦ stageIStep
        (finExtend alpha) (finExtend c) k i := by
  simp [StageILowerFactor, StageILowerLinear]

/-- The loop-derived `L_k` really is lower triangular. -/
theorem stageILowerFactor_lowerTriangular {N : ℕ}
    (alpha : Fin N → ℂ) (k : ℕ) :
    Matrix.BlockTriangular (StageILowerFactor alpha k)
      OrderDual.toDual := by
  intro i j hij
  change i < j at hij
  rw [StageILowerFactor, LinearMap.toMatrix'_apply]
  change stageIStep
      (finExtend alpha)
      (finExtend (Pi.single j 1)) k i = 0
  by_cases hik : (i : ℕ) ≤ k
  · simp [stageIStep, hik, finExtend,
      ne_of_lt hij]
  · have hki : k < (i : ℕ) := Nat.lt_of_not_ge hik
    have hlastle :
        StageILastSaved (finExtend alpha) k ((i : ℕ) - 1) ≤
          (i : ℕ) - 1 :=
      StageILastSaved_le _ _ _ (by omega)
    have hlasti :
        StageILastSaved (finExtend alpha) k ((i : ℕ) - 1) <
          (i : ℕ) := by omega
    have hlastN :
        StageILastSaved (finExtend alpha) k ((i : ℕ) - 1) < N :=
      hlasti.trans i.isLt
    have hlastj :
        StageILastSaved (finExtend alpha) k ((i : ℕ) - 1) <
          (j : ℕ) := hlasti.trans hij
    have hiZero : finExtend (Pi.single j 1) i = 0 := by
      rw [FinExtend_apply]
      simp [ne_of_lt hij]
    have hjlast : j ≠
        (⟨StageILastSaved (finExtend alpha) k
          ((i : ℕ) - 1), hlastN⟩ : Fin N) := by
      exact ne_of_gt hlastj
    have hlastZero :
        finExtend (Pi.single j 1)
            (StageILastSaved (finExtend alpha) k
              ((i : ℕ) - 1)) = 0 := by
      simp [finExtend, hlastN, hjlast]
    simp [stageIStep, hik, hiZero, hlastZero]

/-- Finite Stage I, using exactly the source sweeps `L_0,L_1,...`. -/
noncomputable def stageIFin {N : ℕ}
    (alpha f : Fin N → ℂ) : ℕ → (Fin N → ℂ)
  | 0 => f
  | k + 1 => StageILowerLinear alpha k
      (stageIFin alpha f k)

/-- The finite Stage-I executor is not a new specification: on every source
coordinate it is exactly the original natural-indexed in-place recurrence. -/
theorem stageIFin_eq_stageI {N : ℕ}
    (alpha f : Fin N → ℂ) (steps : ℕ) (i : Fin N) :
    stageIFin alpha f steps i =
      stageI
        (finExtend alpha) (finExtend f) steps i := by
  induction steps generalizing i with
  | zero =>
      simp [stageIFin, stageI]
  | succ k ih =>
      rw [stageIFin, stageI]
      change stageIStep
          (finExtend alpha)
          (finExtend
            (stageIFin alpha f k)) k i =
        stageIStep
          (finExtend alpha)
          (stageI
            (finExtend alpha) (finExtend f) k) k i
      by_cases hik : (i : ℕ) ≤ k
      · simp [stageIStep, hik, ih]
      · have hki : k < (i : ℕ) := Nat.lt_of_not_ge hik
        by_cases hα : finExtend alpha i =
            finExtend alpha ((i : ℕ) - k - 1)
        · simp [stageIStep, hik, hα, ih]
        · have hlastle :
              StageILastSaved (finExtend alpha) k
                  ((i : ℕ) - 1) ≤ (i : ℕ) - 1 :=
            StageILastSaved_le _ _ _ (by omega)
          have hlasti :
              StageILastSaved (finExtend alpha) k
                  ((i : ℕ) - 1) < (i : ℕ) := by omega
          have hlastN :
              StageILastSaved (finExtend alpha) k
                  ((i : ℕ) - 1) < N := hlasti.trans i.isLt
          simp [stageIStep, hik,
            finExtend, i.isLt, hlastN, ih]

/-- Independent two-dimensional divided-difference table for distinct nodes.
The prefix `j ≤ k` consists of coefficients already frozen by earlier
sweeps; the remaining row is the standard ordinary recurrence. -/
noncomputable def OrdinaryDividedDifferenceTable
    (alpha f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, j => f j
  | k + 1, j =>
      if j ≤ k then OrdinaryDividedDifferenceTable alpha f k j
      else
        (OrdinaryDividedDifferenceTable alpha f k j -
            OrdinaryDividedDifferenceTable alpha f k (j - 1)) /
          (alpha j - alpha (j - k - 1))

theorem StageILastSaved_eq_k_of_le
    (alpha : ℕ → ℂ) (k j : ℕ) (hjk : j ≤ k) :
    StageILastSaved alpha k j = k := by
  cases j <;> simp [StageILastSaved, hjk]

/-- With distinct nodes every ordinary branch saves the immediately
preceding table entry, exactly as in the standard divided-difference table. -/
theorem StageILastSaved_eq_pred_of_injective
    (alpha : ℕ → ℂ) (halpha : Function.Injective alpha)
    (k j : ℕ) (hkj : k < j) :
    StageILastSaved alpha k (j - 1) = j - 1 := by
  cases j with
  | zero => omega
  | succ t =>
      by_cases htk : t ≤ k
      · have hkt : k = t := by omega
        simpa [hkt] using
          StageILastSaved_eq_k_of_le alpha k t htk
      · cases t with
        | zero => omega
        | succ r =>
            have hindex : r + 1 ≠ r + 1 - k - 1 := by omega
            have hnode : alpha (r + 1) ≠ alpha (r + 1 - k - 1) :=
              halpha.ne hindex
            simp [StageILastSaved, htk, hnode]

/-- Actual Stage-I invariant in the nonconfluent case: every executable
state equals the mathematical ordinary divided-difference table.  This is a
producer theorem from the loop, not a premise containing interpolation. -/
theorem stageI_ordinary_invariant
    (alpha f : ℕ → ℂ) (halpha : Function.Injective alpha)
    (steps j : ℕ) :
    stageI alpha f steps j =
      OrdinaryDividedDifferenceTable alpha f steps j := by
  induction steps generalizing j with
  | zero => rfl
  | succ k ih =>
      rw [stageI,
        OrdinaryDividedDifferenceTable]
      by_cases hjk : j ≤ k
      · simp [stageIStep, hjk, ih]
      · have hkj : k < j := Nat.lt_of_not_ge hjk
        have hindex : j ≠ j - k - 1 := by omega
        have hnode : alpha j ≠ alpha (j - k - 1) := halpha.ne hindex
        have hlast :=
          StageILastSaved_eq_pred_of_injective alpha halpha k j hkj
        simp [stageIStep, hjk, hnode, hlast, ih]

/-- Natural-indexed form of the source ordering assumption. -/
def ContiguousNodesNat (alpha : ℕ → ℂ) : Prop :=
  ∀ i j, i < j → alpha i = alpha j →
    ∀ m, i ≤ m → m ≤ j → alpha m = alpha i

/-- Initial-segment form of the relation, suitable for a zero-extended finite
source vector. -/
def ContiguousNodesNatOn (alpha : ℕ → ℂ) (N : ℕ) : Prop :=
  ∀ i j, i < j → j < N → alpha i = alpha j →
    ∀ m, i ≤ m → m ≤ j → alpha m = alpha i

theorem FinExtend_contiguousNodesNatOn {N : ℕ}
    {alpha : Fin N → ℂ} (hcontig : ContiguousNodes alpha) :
    ContiguousNodesNatOn (finExtend alpha) N := by
  intro i j hij hjN hα m him hmj
  have hiN : i < N := hij.trans hjN
  have hmN : m < N := lt_of_le_of_lt hmj hjN
  have hαfin : alpha ⟨i, hiN⟩ = alpha ⟨j, hjN⟩ := by
    calc
      alpha ⟨i, hiN⟩ = finExtend alpha i :=
        (FinExtend_apply alpha ⟨i, hiN⟩).symm
      _ = finExtend alpha j := hα
      _ = alpha ⟨j, hjN⟩ := FinExtend_apply alpha ⟨j, hjN⟩
  have hfin := hcontig ⟨i, hiN⟩ ⟨j, hjN⟩ hij hαfin
    ⟨m, hmN⟩ him hmj
  calc
    finExtend alpha m = alpha ⟨m, hmN⟩ :=
      FinExtend_apply alpha ⟨m, hmN⟩
    _ = alpha ⟨i, hiN⟩ := hfin
    _ = finExtend alpha i :=
      (FinExtend_apply alpha ⟨i, hiN⟩).symm

/-- Source recurrence as a two-dimensional confluent divided-
difference table.  In the confluent branch the original derivative datum
`f j` is divided by `(k+1)!`, rather than assuming the in-place loop has
already accumulated the preceding factorial factors. -/
noncomputable def ConfluentDividedDifferenceTable
    (alpha f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, j => f j
  | k + 1, j =>
      if j ≤ k then ConfluentDividedDifferenceTable alpha f k j
      else if alpha j = alpha (j - k - 1) then
        f j / (Nat.factorial (k + 1) : ℂ)
      else
        (ConfluentDividedDifferenceTable alpha f k j -
            ConfluentDividedDifferenceTable alpha f k
              (StageILastSaved alpha k (j - 1))) /
          (alpha j - alpha (j - k - 1))

/-- If the whole active window ends at the same node, the actual in-place
loop has accumulated exactly the factorial normalization. -/
theorem stageI_eq_div_factorial_of_window_equal
    (alpha f : ℕ → ℂ) (k j : ℕ) (hkj : k ≤ j)
    (hwindow : ∀ r, r < k → alpha j = alpha (j - r - 1)) :
    stageI alpha f k j =
      f j / (Nat.factorial k : ℂ) := by
  induction k with
  | zero => simp [stageI]
  | succ k ih =>
      have hkj' : k < j := by omega
      have hprev : ∀ r, r < k → alpha j = alpha (j - r - 1) :=
        fun r hr ↦ hwindow r (hr.trans (Nat.lt_succ_self k))
      have hendpoint : alpha j = alpha (j - k - 1) :=
        hwindow k (Nat.lt_succ_self k)
      rw [stageI]
      simp only [stageIStep,
        Nat.not_le_of_gt hkj', if_false, hendpoint, if_true]
      rw [ih (Nat.le_of_lt hkj') hprev, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hfac : (Nat.factorial k : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero k
      have hsucc : (k + 1 : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      field_simp

/--  invariant for the actual Stage-I graph, including
repeated contiguous nodes and raw derivative data. -/
theorem stageI_confluent_invariant_on
    (alpha f : ℕ → ℂ) (N : ℕ)
    (hcontig : ContiguousNodesNatOn alpha N)
    (steps j : ℕ) (hjN : j < N) :
    stageI alpha f steps j =
      ConfluentDividedDifferenceTable alpha f steps j := by
  induction steps generalizing j with
  | zero => rfl
  | succ k ih =>
      rw [stageI,
        ConfluentDividedDifferenceTable]
      by_cases hjk : j ≤ k
      · simp [stageIStep, hjk, ih j hjN]
      · have hkj : k < j := Nat.lt_of_not_ge hjk
        by_cases hendpoint : alpha j = alpha (j - k - 1)
        · have hleftlt : j - k - 1 < j := by omega
          have hblock : ∀ m, j - k - 1 ≤ m → m ≤ j →
              alpha m = alpha (j - k - 1) :=
            hcontig (j - k - 1) j hleftlt hjN hendpoint.symm
          have hwindow : ∀ r, r < k →
              alpha j = alpha (j - r - 1) := by
            intro r hr
            have hm := hblock (j - r - 1) (by omega) (by omega)
            exact hendpoint.trans hm.symm
          have hfactor :=
            stageI_eq_div_factorial_of_window_equal
              alpha f k j (Nat.le_of_lt hkj) hwindow
          simp only [stageIStep,
            Nat.not_le_of_gt hkj, if_false, hendpoint, if_true]
          rw [hfactor, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          have hfac : (Nat.factorial k : ℂ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero k
          have hsucc : (k + 1 : ℂ) ≠ 0 := by
            exact_mod_cast Nat.succ_ne_zero k
          field_simp
        · have hlastle : StageILastSaved alpha k (j - 1) ≤ j - 1 :=
            StageILastSaved_le _ _ _ (by omega)
          have hlastN : StageILastSaved alpha k (j - 1) < N := by
            omega
          simp [stageIStep, hjk, hendpoint,
            ih j hjN, ih _ hlastN]

theorem stageI_confluent_invariant
    (alpha f : ℕ → ℂ) (hcontig : ContiguousNodesNat alpha)
    (steps j : ℕ) :
    stageI alpha f steps j =
      ConfluentDividedDifferenceTable alpha f steps j := by
  apply stageI_confluent_invariant_on
    alpha f (j + 1) _ steps j (Nat.lt_succ_self j)
  intro i q hiq _hqN hα m him hmq
  exact hcontig i q hiq hα m him hmq

/-- Finite source-facing repeated-node invariant for Stage I of Algorithm
22.2. -/
theorem stageIFin_confluent_invariant {N : ℕ}
    (alpha f : Fin N → ℂ) (hcontig : ContiguousNodes alpha)
    (steps : ℕ) (j : Fin N) :
    stageIFin alpha f steps j =
      ConfluentDividedDifferenceTable
        (finExtend alpha) (finExtend f) steps j := by
  rw [stageIFin_eq_stageI]
  exact stageI_confluent_invariant_on
    _ _ N (FinExtend_contiguousNodesNatOn hcontig) steps j j.isLt

/-- Once a divided-difference coefficient reaches the diagonal it is copied
unchanged by all later Stage-I sweeps. -/
theorem ConfluentDividedDifferenceTable_eq_diagonal_of_le
    (alpha f : ℕ → ℂ) {j steps : ℕ} (hjs : j ≤ steps) :
    ConfluentDividedDifferenceTable alpha f steps j =
      ConfluentDividedDifferenceTable alpha f j j := by
  induction steps with
  | zero =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjs
      subst j
      rfl
  | succ k ih =>
      by_cases hjk : j ≤ k
      · rw [ConfluentDividedDifferenceTable]
        simp only [hjk, if_true]
        exact ih hjk
      · have hj : j = k + 1 := by omega
        subst j
        rfl

/-- Final finite Stage I exposes the diagonal confluent divided differences
used as Newton coefficients. -/
theorem stageIFin_eq_confluent_diagonal {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha)
    (j : Fin (n + 1)) :
    stageIFin alpha f n j =
      ConfluentDividedDifferenceTable
        (finExtend alpha) (finExtend f) j j := by
  rw [stageIFin_confluent_invariant alpha f hcontig]
  exact ConfluentDividedDifferenceTable_eq_diagonal_of_le _ _
    (by omega)

/-- Product `L_{s-1}⋯L_0` of the factors genuinely extracted from Stage I. -/
noncomputable def StageILowerProduct {N : ℕ}
    (alpha : Fin N → ℂ) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | k + 1 => StageILowerFactor alpha k *
      StageILowerProduct alpha k

/-- The finite Stage-I product computes the actual finite Stage-I state. -/
theorem stageILowerProduct_mulVec {N : ℕ}
    (alpha f : Fin N → ℂ) (steps : ℕ) :
    (StageILowerProduct alpha steps).mulVec f =
      stageIFin alpha f steps := by
  induction steps with
  | zero => simp [StageILowerProduct, stageIFin]
  | succ k ih =>
      rw [StageILowerProduct,
        ← Matrix.mulVec_mulVec f (StageILowerFactor alpha k)
          (StageILowerProduct alpha k), ih]
      simp [StageILowerFactor, StageILowerLinear,
        stageIFin]

/-- End-to-end exact state: Stage I generates the Newton
coefficients and Stage II performs the sparse recurrence-basis conversion. -/
noncomputable def vandermondeFactorization
    (theta beta gamma : ℕ → ℂ) {N : ℕ}
    (alpha f : Fin N → ℂ) : ℕ →₀ ℂ :=
  let alphaNat : ℕ → ℂ := fun j ↦ if h : j < N then alpha ⟨j, h⟩ else 0
  let fNat : ℕ → ℂ := fun j ↦ if h : j < N then f ⟨j, h⟩ else 0
  let c := stageI alphaNat fNat N
  stageII theta beta gamma
    (List.ofFn fun i : Fin N ↦ (alpha i, c i))

/-- Exact polynomial invariant for the whole implemented path.
It synthesizes to the Newton nest generated by the actual Stage-I output. -/
theorem newton_invariant
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {N : ℕ} (alpha f : Fin N → ℂ) :
    BasisSynthesis p
        (vandermondeFactorization theta beta gamma alpha f) =
      let alphaNat : ℕ → ℂ := fun j ↦ if h : j < N then alpha ⟨j, h⟩ else 0
      let fNat : ℕ → ℂ := fun j ↦ if h : j < N then f ⟨j, h⟩ else 0
      let c := stageI alphaNat fNat N
      NewtonPolynomialNest
        (List.ofFn fun i : Fin N ↦ (alpha i, c i)) := by
  simp only [vandermondeFactorization]
  apply stageII_correct hp htheta

/-- Vandermonde-like matrix. -/
noncomputable def vandermondeLike {n : ℕ}
    (p : Fin n → Polynomial ℂ) (alpha : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (p i).eval (alpha j)

/-- the polynomial represented in the chosen basis. -/
noncomputable def vandermondePsi {n : ℕ}
    (p : Fin n → Polynomial ℂ) (a : Fin n → ℂ) : Polynomial ℂ :=
  ∑ i : Fin n, Polynomial.C (a i) * p i

/-- Evaluation form of. -/
theorem chebyshevNodeExtremaEval {n : ℕ}
    (p : Fin n → Polynomial ℂ) (a : Fin n → ℂ) (x : ℂ) :
    (vandermondePsi p a).eval x = ∑ i : Fin n, a i * (p i).eval x := by
  simp [vandermondePsi, Polynomial.eval_finsetSum]

/-- , in source order: nested multiplication for a
Newton-form polynomial.  Each pair stores `(alpha_k, c_k)`. -/
def NewtonNest : List (ℂ × ℂ) → ℂ → ℂ
  | [], _x => 0
  | (alpha, c) :: rest, x => (x - alpha) * NewtonNest rest x + c

@[simp]
theorem vandermondeEmpty (x : ℂ) :
    NewtonNest [] x = 0 := rfl

@[simp]
theorem vandermondeStep (alpha c : ℂ)
    (rest : List (ℂ × ℂ)) (x : ℂ) :
    NewtonNest ((alpha, c) :: rest) x =
      (x - alpha) * NewtonNest rest x + c := rfl

/-! The literal primal is recorded next. The repeated-node
Hermite argument identifying the dual factor product with `P⁻ᵀ` is proved
after the finite factor construction below. -/

/-- The descending inner loop in Stage I of the.
For an upper loop index `m`, it visits `j = m, ..., 2`; the updated coordinate
is the source coordinate `k+j`. -/
noncomputable def stageIInner
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (k : ℕ) :
    ℕ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, d => d
  | 1, d => d
  | j + 2, d =>
      let r := j + 2
      let d' := Function.update d (k + r)
        ((gamma (r - 1) / theta (r - 1)) * d (k + r - 2) +
          (beta (r - 1) - alpha k) * d (k + r - 1) +
          d (k + r) / theta (r - 1))
      stageIInner theta beta gamma alpha k (j + 1) d'

/-- The increasing outer loop `k = 0, ..., n-2` in Stage I of.
The natural argument counts completed outer sweeps. -/
noncomputable def stageIOuter
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (n : ℕ) :
    ℕ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, d => d
  | k + 1, d =>
      let previous :=
        stageIOuter theta beta gamma alpha n k d
      let swept :=
        stageIInner theta beta gamma alpha k (n - k) previous
      Function.update swept (k + 1)
        ((beta 0 - alpha k) * swept k + swept (k + 1) / theta 0)

/-- Stage I of the algorithm, including the final source assignment to `d_n`.
Here `n` is the largest vector index, so the vector has length `n+1`. -/
noncomputable def vandermondeStageI
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (n : ℕ)
    (b : ℕ → ℂ) : ℕ → ℂ :=
  if n = 0 then b
  else
    let d := stageIOuter theta beta gamma alpha n (n - 1) b
    Function.update d n
      ((beta 0 - alpha (n - 1)) * d (n - 1) + d n / theta 0)

/-- The descending inner loop in Stage II of. Besides the
in-place vector it returns the source variable `xlast`.  Calling it with
`count = n-k` visits exactly `j = n, ..., k+1`. -/
noncomputable def stageIIInner
    (alpha : ℕ → ℂ) (k : ℕ) :
    ℕ → (ℕ → ℂ) → ℂ → ((ℕ → ℂ) × ℂ)
  | 0, x, xlast => (x, xlast)
  | count + 1, x, xlast =>
      let j := k + count + 1
      if alpha j = alpha (j - k - 1) then
        stageIIInner alpha k count
          (Function.update x j (x j / (k + 1 : ℂ))) xlast
      else
        let temp := x j / (alpha j - alpha (j - k - 1))
        stageIIInner alpha k count
          (Function.update x j (temp - xlast)) temp

/-- The descending outer recursion `k = s-1, ..., 0` in Stage II of
Naming this source loop separately exposes its induction
principle while retaining the printed in-place update order. -/
noncomputable def stageIIOuter
    (alpha : ℕ → ℂ) (n : ℕ) : ℕ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, y => y
  | k + 1, y =>
      let result := stageIIInner alpha k (n - k) y 0
      stageIIOuter alpha n k
        (Function.update result.1 k (result.1 k - result.2))

/-- The descending outer loop `k = n-1, ..., 0` in Stage II of Algorithm
22.3. -/
noncomputable def vandermondeStageII
    (alpha : ℕ → ℂ) (n : ℕ) (x : ℕ → ℂ) : ℕ → ℂ :=
  stageIIOuter alpha n n x

/-- The actual two-stage primal. Its output is restricted to
the source vector indices `0, ..., n`; the internal natural-indexed state makes
the printed in-place update order explicit. -/
noncomputable def orthogonalBasisCoefficientSolve
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha b : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  let alphaNat : ℕ → ℂ := fun j ↦ if h : j < n + 1 then alpha ⟨j, h⟩ else 0
  let bNat : ℕ → ℂ := fun j ↦ if h : j < n + 1 then b ⟨j, h⟩ else 0
  let d := vandermondeStageI theta beta gamma alphaNat n bNat
  fun i ↦ vandermondeStageII alphaNat n d i

/-- The confluent branch of the actual Stage-II inner loop. -/
theorem stageIIInner_of_equal
    (alpha : ℕ → ℂ) (k count : ℕ) (x : ℕ → ℂ) (xlast : ℂ)
    (hα : alpha (k + count + 1) = alpha (k + count + 1 - k - 1)) :
    stageIIInner alpha k (count + 1) x xlast =
      stageIIInner alpha k count
        (Function.update x (k + count + 1)
          (x (k + count + 1) / (k + 1 : ℂ))) xlast := by
  simp [stageIIInner, hα]

/-- The ordinary divided-difference branch of the actual Stage-II inner loop. -/
theorem stageIIInner_of_distinct
    (alpha : ℕ → ℂ) (k count : ℕ) (x : ℕ → ℂ) (xlast : ℂ)
    (hα : alpha (k + count + 1) ≠ alpha (k + count + 1 - k - 1)) :
    stageIIInner alpha k (count + 1) x xlast =
      let temp := x (k + count + 1) /
        (alpha (k + count + 1) - alpha (k + count + 1 - k - 1))
      stageIIInner alpha k count
        (Function.update x (k + count + 1) (temp - xlast)) temp := by
  simp [stageIIInner, hα]

/-- The two assignments preceding the backward loop in the printed Stage II of
The parameter `n` is the largest source vector index. -/
noncomputable def printedStageIIInitial
    (theta beta : ℕ → ℂ) (alpha : ℕ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) : ℕ → ℂ :=
  if n = 0 then c
  else
    Function.update
      (Function.update c (n - 1)
        (c (n - 1) + (beta 0 - alpha (n - 1)) * c n))
      n (c n / theta 0)

/-- One simultaneous mathematical view of the source's in-place update for a
fixed `k` in Stage II of. The ascending inner loop has
the same values because every right-hand side reads only coordinates at or
above the coordinate being written. -/
noncomputable def printedStageIIStep
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (n k : ℕ)
    (a : ℕ → ℂ) : ℕ → ℂ :=
  fun i ↦
    if i = k then
      a k + (beta 0 - alpha k) * a (k + 1) +
        (gamma 1 / theta 1) * a (k + 2)
    else if k < i ∧ i + 2 ≤ n then
      let j := i - k
      a i / theta (j - 1) + (beta j - alpha k) * a (i + 1) +
        (gamma (j + 1) / theta (j + 1)) * a (i + 2)
    else if i = n - 1 then
      a (n - 1) / theta (n - k - 2) +
        (beta (n - k - 1) - alpha k) * a n
    else if i = n then
      a n / theta (n - k - 1)
    else
      a i

/-- The descending source loop `k = n-2, ..., 0` in Stage II of Algorithm
22.2.  Calling this function with `steps = n-1` executes exactly that range. -/
noncomputable def printedStageIIOuter
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (n : ℕ) :
    ℕ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, a => a
  | k + 1, a =>
      printedStageIIOuter theta beta gamma alpha n k
        (printedStageIIStep theta beta gamma alpha n k a)

/-- The literal Stage II of the algorithm, with its special first two
assignments followed by the descending outer loop. -/
noncomputable def printedStageII
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) : ℕ → ℂ :=
  let initial := printedStageIIInitial theta beta alpha n c
  printedStageIIOuter theta beta gamma alpha n (n - 1) initial

/--  as the actual fixed-`k` state recurrence implemented by
the printed Stage-II outer loop. -/
theorem orthogonalBasisOuterStage_succ
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (n k : ℕ)
    (a : ℕ → ℂ) :
    printedStageIIOuter theta beta gamma alpha n (k + 1) a =
      printedStageIIOuter theta beta gamma alpha n k
        (printedStageIIStep theta beta gamma alpha n k a) := rfl

theorem printedStageIIStep_add
    (theta beta gamma alpha a b : ℕ → ℂ) (n k : ℕ) :
    printedStageIIStep theta beta gamma alpha n k (a + b) =
      printedStageIIStep theta beta gamma alpha n k a +
        printedStageIIStep theta beta gamma alpha n k b := by
  funext i
  simp only [printedStageIIStep, Pi.add_apply]
  split_ifs <;> ring

theorem printedStageIIStep_smul
    (theta beta gamma alpha a : ℕ → ℂ) (z : ℂ) (n k : ℕ) :
    printedStageIIStep theta beta gamma alpha n k (z • a) =
      z • printedStageIIStep theta beta gamma alpha n k a := by
  funext i
  simp only [printedStageIIStep, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The actual `k`th Stage-II sweep as a linear map on the finite source
vector. This is the matrix-free producer of the `U_k`. -/
noncomputable def StageIIUpperLinear
    (theta beta gamma : ℕ → ℂ) {n : ℕ} (alpha : Fin (n + 1) → ℂ) (k : ℕ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun a := fun i ↦
    printedStageIIStep theta beta gamma
      (finExtend alpha) n k (finExtend a) i
  map_add' a b := by
    rw [FinExtend_add,
      printedStageIIStep_add]
    rfl
  map_smul' z a := by
    rw [FinExtend_smul,
      printedStageIIStep_smul]
    rfl

/-- The finite upper factor `U_k` produced from the actual Stage-II sweep. -/
noncomputable def StageIIUpperFactor
    (theta beta gamma : ℕ → ℂ) {n : ℕ} (alpha : Fin (n + 1) → ℂ) (k : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  LinearMap.toMatrix' (StageIIUpperLinear theta beta gamma alpha k)

/-- The extracted upper factor acts exactly as the printed Stage-II sweep. -/
@[simp]
theorem stageIIUpperFactor_mulVec
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    (StageIIUpperFactor theta beta gamma alpha k).mulVec a =
      fun i : Fin (n + 1) ↦
        printedStageIIStep theta beta gamma
          (finExtend alpha) n k (finExtend a) i := by
  simp [StageIIUpperFactor, StageIIUpperLinear]

/-- The loop-derived `U_k` really is upper triangular. -/
theorem stageIIUpperFactor_upperTriangular
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (k : ℕ) :
    Matrix.BlockTriangular
      (StageIIUpperFactor theta beta gamma alpha k) id := by
  intro i j hji
  change j < i at hji
  have hjiNat : (j : ℕ) < (i : ℕ) := hji
  rw [StageIIUpperFactor, LinearMap.toMatrix'_apply]
  change printedStageIIStep theta beta gamma
      (finExtend alpha) n k (finExtend (Pi.single j 1)) i = 0
  simp only [printedStageIIStep]
  split_ifs with hiK hInterior hiLast hiN
  · have hk0 : k ≠ (j : ℕ) := by omega
    have hk1 : k + 1 ≠ (j : ℕ) := by omega
    have hk2 : k + 2 ≠ (j : ℕ) := by omega
    simp [FinExtend_single, hk0, hk1, hk2]
  · have hi0 : (i : ℕ) ≠ (j : ℕ) := by omega
    have hi1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    have hi2 : (i : ℕ) + 2 ≠ (j : ℕ) := by omega
    simp [FinExtend_single, Fin.ext_iff,
      hi0, hi1, hi2]
  · have hn1 : n - 1 ≠ (j : ℕ) := by omega
    have hn : n ≠ (j : ℕ) := by omega
    simp [FinExtend_single, hn1, hn]
  · have hn : n ≠ (j : ℕ) := by omega
    simp [FinExtend_single, hn]
  · have hi0 : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [Fin.ext_iff, hi0]

/-- Finite Stage II.  At `steps = n` this applies
`U_0⋯U_{n-1}` in exactly the descending source-loop order. -/
noncomputable def stageIIFin
    (theta beta gamma : ℕ → ℂ) {n : ℕ} (alpha : Fin (n + 1) → ℂ) :
    ℕ → (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ)
  | 0, a => a
  | k + 1, a => stageIIFin theta beta gamma alpha k
      (StageIIUpperLinear theta beta gamma alpha k a)

/-- Tail vector reindexed so coordinate `k+r` becomes sparse coefficient `r`.
This exposes the shifted coefficient convention used by the printed Stage-II
loop. -/
noncomputable def ShiftedCoefficients {n : ℕ} (k : ℕ)
    (a : Fin (n + 1) → ℂ) : ℕ →₀ ℂ := by
  classical
  exact Finsupp.onFinset (Finset.range (n + 1 - k))
    (fun r => finExtend a (k + r)) (by
      intro r hr
      simp only [Finset.mem_range]
      by_contra hnot
      have hout : ¬ k + r < n + 1 := by omega
      simp [finExtend, hout] at hr)

@[simp]
theorem ShiftedCoefficients_apply {n : ℕ} (k r : ℕ)
    (a : Fin (n + 1) → ℂ) :
    ShiftedCoefficients k a r = finExtend a (k + r) := by
  simp [ShiftedCoefficients]

/-- One literal `U_k` sweep is exactly one sparse `(x-alpha_k)q+c_k`
coefficient update after reindexing the active tail. -/
theorem printedStageIIStep_shifted {n : ℕ}
    (theta beta gamma : ℕ → ℂ) (alpha a : Fin (n + 1) → ℂ)
    (k : ℕ) (hk : k ≤ n) :
    ShiftedCoefficients k
        (fun i : Fin (n + 1) =>
          printedStageIIStep theta beta gamma
            (finExtend alpha) n k (finExtend a) i) =
      Finsupp.single 0 (finExtend a k) +
        BasisMultiply theta beta gamma (finExtend alpha k)
          (ShiftedCoefficients (k + 1) a) := by
  classical
  ext r
  rw [ShiftedCoefficients_apply]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  rw [basisMultiply_apply]
  simp only [ShiftedCoefficients_apply]
  cases r with
  | zero =>
      have hklt : k < n + 1 := by omega
      simp only [Nat.add_zero, zero_add, Nat.zero_sub]
      rw [FinExtend_apply
        (fun i : Fin (n + 1) =>
          printedStageIIStep theta beta gamma
            (finExtend alpha) n k (finExtend a) i)
        ⟨k, hklt⟩]
      simp [printedStageIIStep]
      ring
  | succ r =>
      simp only [Nat.succ_ne_zero, if_false, Nat.zero_ne_add_one,
        Nat.add_sub_cancel, zero_add]
      by_cases hi : k + (r + 1) < n + 1
      · conv_lhs => rw [finExtend, dite_eq_left hi]
        change printedStageIIStep theta beta gamma
            (finExtend alpha) n k (finExtend a) (k + (r + 1)) = _
        have hne : k + (r + 1) ≠ k := by omega
        simp only [printedStageIIStep, ite_eq_right hne]
        by_cases hinterior : k < k + (r + 1) ∧ k + (r + 1) + 2 ≤ n
        · rw [ite_eq_left hinterior]
          have hj : k + (r + 1) - k = r + 1 := by omega
          have hi0 : k + 1 + r = k + (r + 1) := by omega
          have hi1 : k + 1 + (r + 1) = k + (r + 1) + 1 := by omega
          have hi2 : k + 1 + (r + 1 + 1) = k + (r + 1) + 2 := by omega
          rw [hj]
          simp only [Nat.add_sub_cancel]
          rw [hi0, hi1, hi2]
        · rw [ite_eq_right hinterior]
          by_cases hlast : k + (r + 1) = n - 1
          · rw [ite_eq_left hlast]
            have hr : r = n - k - 2 := by omega
            have hr1 : r + 1 = n - k - 1 := by omega
            have hbeta : n - k - 2 + 1 = n - k - 1 := by omega
            have hi0 : k + 1 + r = n - 1 := by omega
            have hi1 : k + 1 + (r + 1) = n := by omega
            have hout : ¬ k + 1 + (r + 1 + 1) < n + 1 := by omega
            have hzero : finExtend a (k + 1 + (r + 1 + 1)) = 0 := by
              simp [finExtend, hout]
            rw [hi0, hi1, hzero, hr, hbeta]
            ring
          · have hn : k + (r + 1) = n := by omega
            have hnlast : k + (r + 1) ≠ n - 1 := hlast
            rw [ite_eq_right hnlast, ite_eq_left hn]
            have hr : r = n - k - 1 := by omega
            have hi0 : k + 1 + r = n := by omega
            have hout1 : ¬ k + 1 + (r + 1) < n + 1 := by omega
            have hout2 : ¬ k + 1 + (r + 1 + 1) < n + 1 := by omega
            have hzero1 : finExtend a (k + 1 + (r + 1)) = 0 := by
              simp [finExtend, hout1]
            have hzero2 : finExtend a (k + 1 + (r + 1 + 1)) = 0 := by
              simp [finExtend, hout2]
            rw [hi0, hzero1, hzero2, hr]
            ring
      · conv_lhs => rw [finExtend, dite_eq_right hi]
        have hout0 : ¬ k + 1 + r < n + 1 := by omega
        have hout1 : ¬ k + 1 + (r + 1) < n + 1 := by omega
        have hout2 : ¬ k + 1 + (r + 1 + 1) < n + 1 := by omega
        have hzero0 : finExtend a (k + 1 + r) = 0 := by
          simp [finExtend, hout0]
        have hzero1 : finExtend a (k + 1 + (r + 1)) = 0 := by
          simp [finExtend, hout1]
        have hzero2 : finExtend a (k + 1 + (r + 1 + 1)) = 0 := by
          simp [finExtend, hout2]
        rw [hzero0, hzero1, hzero2]
        ring

/-- A finite Newton prefix wrapped around an arbitrary tail polynomial. -/
noncomputable def NewtonPrefixTail (alpha c : ℕ → ℂ) :
    ℕ → ℕ → Polynomial ℂ → Polynomial ℂ
  | _start, 0, q => q
  | start, count + 1, q =>
      Polynomial.C (c start) +
        (Polynomial.X - Polynomial.C (alpha start)) *
          NewtonPrefixTail alpha c (start + 1) count q

theorem NewtonPrefixTail_append (alpha c : ℕ → ℂ)
    (start count : ℕ) (q : Polynomial ℂ) :
    NewtonPrefixTail alpha c start (count + 1) q =
      NewtonPrefixTail alpha c start count
        (Polynomial.C (c (start + count)) +
          (Polynomial.X - Polynomial.C (alpha (start + count))) * q) := by
  induction count generalizing start with
  | zero => simp [NewtonPrefixTail]
  | succ count ih =>
      change Polynomial.C (c start) +
          (Polynomial.X - Polynomial.C (alpha start)) *
            NewtonPrefixTail alpha c (start + 1) (count + 1) q =
        Polynomial.C (c start) +
          (Polynomial.X - Polynomial.C (alpha start)) *
            NewtonPrefixTail alpha c (start + 1) count
              (Polynomial.C (c (start + (count + 1))) +
                (Polynomial.X - Polynomial.C (alpha (start + (count + 1)))) * q)
      rw [ih (start + 1)]
      have hindex : start + 1 + count = start + (count + 1) := by omega
      rw [hindex]

theorem NewtonPrefixTail_congr_c
    (alpha c d : ℕ → ℂ) (start count : ℕ) (q : Polynomial ℂ)
    (hcd : ∀ r, r < count → c (start + r) = d (start + r)) :
    NewtonPrefixTail alpha c start count q =
      NewtonPrefixTail alpha d start count q := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp only [NewtonPrefixTail]
      have h0 : c start = d start := by
        simpa using hcd 0 (by omega)
      rw [h0]
      have htail : NewtonPrefixTail alpha c (start + 1) count q =
          NewtonPrefixTail alpha d (start + 1) count q := by
        apply ih (start := start + 1)
        intro r hr
        have hindex : start + 1 + r = start + (r + 1) := by omega
        rw [hindex]
        exact hcd (r + 1) (by omega)
      rw [htail]

theorem stageIIUpperLinear_of_lt {n : ℕ}
    (theta beta gamma : ℕ → ℂ) (alpha a : Fin (n + 1) → ℂ)
    (k : ℕ) (hk : k < n) (i : Fin (n + 1)) (hi : (i : ℕ) < k) :
    StageIIUpperLinear theta beta gamma alpha k a i = a i := by
  have hik : (i : ℕ) ≠ k := by omega
  have hinterior : ¬(k < (i : ℕ) ∧ (i : ℕ) + 2 ≤ n) := by omega
  have hilast : (i : ℕ) ≠ n - 1 := by omega
  have hin : (i : ℕ) ≠ n := by omega
  simp [StageIIUpperLinear,
    printedStageIIStep, hik, hinterior, hilast, hin]

theorem stageIIUpperLinear_extend_of_lt {n : ℕ}
    (theta beta gamma : ℕ → ℂ) (alpha a : Fin (n + 1) → ℂ)
    (k r : ℕ) (hk : k < n) (hr : r < k) :
    finExtend (StageIIUpperLinear theta beta gamma alpha k a) r =
      finExtend a r := by
  have hrN : r < n + 1 := by omega
  rw [show finExtend
      (StageIIUpperLinear theta beta gamma alpha k a) r =
        StageIIUpperLinear theta beta gamma alpha k a ⟨r, hrN⟩ by
      simp [finExtend, hrN]]
  rw [stageIIUpperLinear_of_lt theta beta gamma alpha a k hk ⟨r, hrN⟩ hr]
  simp [finExtend, hrN]

/-- Literal finite Stage-II loop invariant: the first `steps` Newton nodes
wrap the still-shifted tail polynomial. -/
theorem stageIIFin_polynomial_invariant
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (steps : ℕ) (hsteps : steps ≤ n) :
    BasisSynthesis p
        (ShiftedCoefficients 0
          (stageIIFin theta beta gamma alpha steps a)) =
      NewtonPrefixTail (finExtend alpha) (finExtend a)
        0 steps
        (BasisSynthesis p (ShiftedCoefficients steps a)) := by
  induction steps generalizing a with
  | zero => rfl
  | succ k ih =>
      rw [stageIIFin]
      let b := StageIIUpperLinear theta beta gamma alpha k a
      change BasisSynthesis p
          (ShiftedCoefficients 0
            (stageIIFin theta beta gamma alpha k b)) = _
      rw [ih b (by omega)]
      have hk : k < n := by omega
      rw [NewtonPrefixTail_congr_c
        (finExtend alpha) (finExtend b) (finExtend a)
        0 k (BasisSynthesis p (ShiftedCoefficients k b)) (by
          intro r hr
          simpa [b] using stageIIUpperLinear_extend_of_lt
            theta beta gamma alpha a k r hk (by omega))]
      have hshift : ShiftedCoefficients k b =
          StageIICoefficientStep theta beta gamma
            (finExtend alpha k) (finExtend a k)
            (ShiftedCoefficients (k + 1) a) := by
        simpa [b, StageIIUpperLinear,
          StageIICoefficientStep] using
          printedStageIIStep_shifted theta beta gamma alpha a k
            (by omega)
      rw [hshift, stageIICoefficientStep_correct hp htheta]
      rw [NewtonPrefixTail_append]
      apply congrArg
        (NewtonPrefixTail
          (finExtend alpha) (finExtend a) 0 k)
      simp only [Nat.zero_add]
      ring

theorem ShiftedCoefficients_last {n : ℕ}
    (a : Fin (n + 1) → ℂ) :
    ShiftedCoefficients n a = Finsupp.single 0 (finExtend a n) := by
  classical
  ext r
  cases r with
  | zero => simp
  | succ r =>
      have hout : ¬ n + (r + 1) < n + 1 := by omega
      simp [ShiftedCoefficients_apply, finExtend, hout]

theorem NewtonPrefixTail_eq_nest (alpha c : ℕ → ℂ)
    (start count : ℕ) :
    NewtonPrefixTail alpha c start count
        (Polynomial.C (c (start + count))) =
      NewtonPolynomialNest
        (List.ofFn fun i : Fin (count + 1) =>
          (alpha (start + i), c (start + i))) := by
  induction count generalizing start with
  | zero => simp [NewtonPrefixTail, NewtonPolynomialNest]
  | succ count ih =>
      rw [List.ofFn_succ]
      simp only [NewtonPrefixTail, NewtonPolynomialNest]
      have htail : start + (count + 1) = start + 1 + count := by omega
      rw [htail]
      rw [ih (start + 1)]
      simp only [Fin.val_zero, Nat.add_zero]
      have hfun :
          (fun i : Fin (count + 1) =>
            (alpha (start + 1 + i), c (start + 1 + i))) =
          (fun i : Fin (count + 1) =>
            (alpha (start + i.succ), c (start + i.succ))) := by
        funext i
        congr 2 <;> simp <;> omega
      rw [hfun]

/-- The literal finite Stage-II loop synthesizes to the nested Newton
polynomial; this is the direct bridge from the printed loop to the relation. -/
theorem stageIIFin_polynomial_correct
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha c : Fin (n + 1) → ℂ) :
    BasisSynthesis p
        (ShiftedCoefficients 0
          (stageIIFin theta beta gamma alpha n c)) =
      NewtonPolynomialNest
        (List.ofFn fun i : Fin (n + 1) => (alpha i, c i)) := by
  rw [stageIIFin_polynomial_invariant hp htheta alpha c n (by omega)]
  rw [ShiftedCoefficients_last]
  simp only [BasisSynthesis, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, hp.1,
    Polynomial.smul_eq_C_mul, mul_one]
  have hnest := NewtonPrefixTail_eq_nest
    (finExtend alpha) (finExtend c) 0 n
  simp only [Nat.zero_add] at hnest
  rw [hnest]
  congr 2
  funext i
  simp

theorem ShiftedCoefficients_zero_eq_sum {n : ℕ}
    (a : Fin (n + 1) → ℂ) :
    ShiftedCoefficients 0 a =
      ∑ i : Fin (n + 1), Finsupp.single (i : ℕ) (a i) := by
  classical
  ext r
  by_cases hr : r < n + 1
  · let i : Fin (n + 1) := ⟨r, hr⟩
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · simp [ShiftedCoefficients_apply, finExtend, hr, i]
    · intro j _hju hji
      have hne : (j : ℕ) ≠ r := by
        intro h
        apply hji
        exact Fin.ext h
      simp [hne]
    · simp
  · rw [Finsupp.finsetSum_apply]
    have hleft : ShiftedCoefficients 0 a r = 0 := by
      simp [ShiftedCoefficients_apply, finExtend, hr]
    rw [hleft]
    symm
    apply Finset.sum_eq_zero
    intro i _hi
    have hne : (i : ℕ) ≠ r := by omega
    simp [hne]

theorem basisSynthesis_shifted_zero {n : ℕ}
    (p : ℕ → Polynomial ℂ) (a : Fin (n + 1) → ℂ) :
    BasisSynthesis p (ShiftedCoefficients 0 a) =
      BasisExpansion (fun i : Fin (n + 1) => p i) a := by
  rw [ShiftedCoefficients_zero_eq_sum]
  simp [BasisSynthesis, BasisExpansion,
    Polynomial.smul_eq_C_mul]

/-- Source-facing literal Stage-II correctness in the finite recurrence basis. -/
theorem stageIIFin_correct
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha c : Fin (n + 1) → ℂ) :
    BasisExpansion (fun i : Fin (n + 1) => p i)
        (stageIIFin theta beta gamma alpha n c) =
      NewtonPolynomialNest
        (List.ofFn fun i : Fin (n + 1) => (alpha i, c i)) := by
  rw [← basisSynthesis_shifted_zero]
  exact stageIIFin_polynomial_correct hp htheta alpha c

/-- Product `U_0⋯U_{s-1}` of the factors produced from Stage II. -/
noncomputable def StageIIUpperProduct
    (theta beta gamma : ℕ → ℂ) {n : ℕ} (alpha : Fin (n + 1) → ℂ) :
    ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  | 0 => 1
  | k + 1 => StageIIUpperProduct theta beta gamma alpha k *
      StageIIUpperFactor theta beta gamma alpha k

/-- The finite Stage-II product computes the actual Stage-II loop. -/
theorem stageIIUpperProduct_mulVec
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (steps : ℕ) :
    (StageIIUpperProduct theta beta gamma alpha steps).mulVec a =
      stageIIFin theta beta gamma alpha steps a := by
  induction steps generalizing a with
  | zero => simp [StageIIUpperProduct, stageIIFin]
  | succ k ih =>
      rw [StageIIUpperProduct,
        ← Matrix.mulVec_mulVec a
          (StageIIUpperProduct theta beta gamma alpha k)
          (StageIIUpperFactor theta beta gamma alpha k),
        stageIIUpperFactor_mulVec, ih]
      rfl

/-- The actual two-stage dual. -/
noncomputable def vandermondeFactorizationPrinted
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  let c := stageIFin alpha f n
  stageIIFin theta beta gamma alpha n c

/-- The complete literal path synthesizes to the Newton nest
whose coefficients are produced by its actual Stage-I loop. -/
theorem printed_newton_invariant
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    BasisExpansion (fun i : Fin (n + 1) => p i)
        (vandermondeFactorizationPrinted theta beta gamma alpha f) =
      NewtonPolynomialNest
        (List.ofFn fun i : Fin (n + 1) =>
          (alpha i, stageIFin alpha f n i)) := by
  unfold vandermondeFactorizationPrinted
  exact stageIIFin_correct hp htheta alpha _

/-- The finite product in the equation, produced from the two actual
loop graphs.  No inverse or target factorization is assumed here. -/
noncomputable def factorProduct
    (theta beta gamma : ℕ → ℂ) {n : ℕ} (alpha : Fin (n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  StageIIUpperProduct theta beta gamma alpha n *
    StageILowerProduct alpha n

/-- for four nodes (`n = 3`), the generic factor product
    specializes to the six displayed factors `U₀ U₁ U₂ L₂ L₁ L₀`.
    The entries of these factors are the definitions immediately preceding
, so this theorem is the source-label bridge for the displayed
    four-by-four example rather than a second factorization assumption. -/
theorem four_node_six_factor
    (theta beta gamma : ℕ → ℂ) (alpha : Fin 4 → ℂ) :
    factorProduct theta beta gamma alpha =
      ((StageIIUpperFactor theta beta gamma alpha 0 *
          StageIIUpperFactor theta beta gamma alpha 1) *
          StageIIUpperFactor theta beta gamma alpha 2) *
        (StageILowerFactor alpha 2 *
          (StageILowerFactor alpha 1 *
            StageILowerFactor alpha 0)) := by
  simp [factorProduct,
    StageIIUpperProduct, StageILowerProduct]

/-- Algorithmic half of the equation: the loop-derived finite product
acts exactly as the implemented. -/
theorem algorithm_product
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    (factorProduct theta beta gamma alpha).mulVec f =
      vandermondeFactorizationPrinted theta beta gamma alpha f := by
  rw [factorProduct,
    ← Matrix.mulVec_mulVec f
      (StageIIUpperProduct theta beta gamma alpha n)
      (StageILowerProduct alpha n),
    stageILowerProduct_mulVec,
    stageIIUpperProduct_mulVec]
  rfl

/-! ### Hermite interpolation and the inverse half of

The lemmas below derive repeated-node interpolation from monic polynomial
quotients, the actual Stage-I table, and the literal Stage-II synthesis.
No inverse or interpolation conclusion is assumed as a premise. -/

noncomputable def HermiteWindowQuotient (alpha : ℕ → ℂ) (start : ℕ)
    (q : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => q
  | k + 1 => HermiteWindowQuotient alpha start q k /ₘ
      (Polynomial.X - Polynomial.C (alpha (start + k)))

noncomputable def HermiteWindowDD (alpha : ℕ → ℂ) (q : Polynomial ℂ)
    (start k : ℕ) : ℂ :=
  (HermiteWindowQuotient alpha start q k).eval (alpha (start + k))

theorem Hermite_reconstruct_divByMonic (q : Polynomial ℂ) (a : ℂ) :
    q = Polynomial.C (q.eval a) +
      (Polynomial.X - Polynomial.C a) *
        (q /ₘ (Polynomial.X - Polynomial.C a)) := by
  rw [Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
  ring

theorem Hermite_hasseDeriv_divByMonic_eval (q : Polynomial ℂ) (a : ℂ) (k : ℕ) :
    (Polynomial.hasseDeriv k
        (q /ₘ (Polynomial.X - Polynomial.C a))).eval a =
      (Polynomial.hasseDeriv (k + 1) q).eval a := by
  rw [← Polynomial.taylor_coeff, ← Polynomial.taylor_coeff]
  nth_rewrite 2 [Hermite_reconstruct_divByMonic q a]
  rw [map_add (Polynomial.taylor a), Polynomial.taylor_mul]
  simp [Polynomial.taylor_X, Polynomial.taylor_C,
    Polynomial.coeff_add, Polynomial.coeff_X_mul]

theorem Hermite_repeated_windowQuotient_hasse
    (alpha : ℕ → ℂ) (q : Polynomial ℂ) (start k : ℕ)
    (hrepeat : ∀ r, r < k → alpha (start + r) = alpha (start + k)) :
    ∀ m,
      (Polynomial.hasseDeriv m (HermiteWindowQuotient alpha start q k)).eval
          (alpha (start + k)) =
        (Polynomial.hasseDeriv (m + k) q).eval (alpha (start + k)) := by
  induction k with
  | zero => simp [HermiteWindowQuotient]
  | succ k ih =>
      have hprefix : ∀ r, r < k → alpha (start + r) = alpha (start + k) := by
        intro r hr
        exact (hrepeat r (by omega)).trans (hrepeat k (by omega)).symm
      have hlast : alpha (start + k) = alpha (start + (k + 1)) :=
        hrepeat k (by omega)
      intro m
      simp only [HermiteWindowQuotient]
      rw [hlast]
      rw [Hermite_hasseDeriv_divByMonic_eval]
      rw [← hlast]
      rw [ih hprefix (m + 1)]
      have hindex : m + 1 + k = m + (k + 1) := by omega
      rw [hindex]

theorem Hermite_repeated_windowDD_eq_hasse
    (alpha : ℕ → ℂ) (q : Polynomial ℂ) (start k : ℕ)
    (hrepeat : ∀ r, r < k → alpha (start + r) = alpha (start + k)) :
    HermiteWindowDD alpha q start k =
      (Polynomial.hasseDeriv k q).eval (alpha (start + k)) := by
  simpa [HermiteWindowDD] using
    Hermite_repeated_windowQuotient_hasse alpha q start k hrepeat 0

noncomputable def HermiteNodeOrder (alpha : ℕ → ℂ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if alpha (j + 1) = alpha j then HermiteNodeOrder alpha j + 1 else 0

theorem HermiteNodeOrder_le (alpha : ℕ → ℂ) (j : ℕ) :
    HermiteNodeOrder alpha j ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [HermiteNodeOrder]
      split_ifs <;> omega

theorem HermiteNodeOrder_recent_equal (alpha : ℕ → ℂ) {j r : ℕ}
    (hr : r < HermiteNodeOrder alpha j) :
    alpha (j - r - 1) = alpha j := by
  induction j generalizing r with
  | zero => simp [HermiteNodeOrder] at hr
  | succ j ih =>
      simp only [HermiteNodeOrder] at hr
      by_cases hnode : alpha (j + 1) = alpha j
      · rw [ite_eq_left hnode] at hr
        cases r with
        | zero => simpa using hnode.symm
        | succ r =>
            have hr' : r < HermiteNodeOrder alpha j := by omega
            have hindex : j + 1 - (r + 1) - 1 = j - r - 1 := by omega
            rw [hindex, ih hr']
            exact hnode.symm
      · rw [ite_eq_right hnode] at hr
        omega

theorem HermiteNodeOrder_boundary_ne (alpha : ℕ → ℂ) {j : ℕ}
    (hj : HermiteNodeOrder alpha j < j) :
    alpha j ≠ alpha (j - HermiteNodeOrder alpha j - 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
      simp only [HermiteNodeOrder] at hj ⊢
      by_cases hnode : alpha (j + 1) = alpha j
      · rw [ite_eq_left hnode] at hj ⊢
        have hj' : HermiteNodeOrder alpha j < j := by omega
        have hb := ih hj'
        have hindex : j + 1 - (HermiteNodeOrder alpha j + 1) - 1 =
            j - HermiteNodeOrder alpha j - 1 := by omega
        rw [hindex]
        intro h
        exact hb (hnode.symm.trans h)
      · rw [ite_eq_right hnode] at hj ⊢
        simpa using hnode

theorem HermiteNodeOrder_ne_of_le
    (alpha : ℕ → ℂ) (hcontig : ContiguousNodesNat alpha)
    {j k : ℕ} (horder : HermiteNodeOrder alpha j ≤ k) (hkj : k < j) :
    alpha j ≠ alpha (j - k - 1) := by
  intro hEq
  have horderj : HermiteNodeOrder alpha j < j := horder.trans_lt hkj
  have hboundary := HermiteNodeOrder_boundary_ne alpha horderj
  have hleft : j - k - 1 < j := by omega
  have hblock := hcontig (j - k - 1) j hleft hEq.symm
    (j - HermiteNodeOrder alpha j - 1) (by omega) (by omega)
  exact hboundary (hEq.trans hblock.symm)

theorem HermiteNodeOrder_lt_of_equal
    (alpha : ℕ → ℂ) (hcontig : ContiguousNodesNat alpha)
    {j k : ℕ} (hkj : k < j) (hEq : alpha j = alpha (j - k - 1)) :
    k < HermiteNodeOrder alpha j := by
  by_contra h
  exact HermiteNodeOrder_ne_of_le alpha hcontig (Nat.le_of_not_gt h) hkj hEq

theorem HermiteNodeOrder_ne_of_le_on
    (alpha : ℕ → ℂ) (N : ℕ) (hcontig : ContiguousNodesNatOn alpha N)
    {j k : ℕ} (hjN : j < N) (horder : HermiteNodeOrder alpha j ≤ k) (hkj : k < j) :
    alpha j ≠ alpha (j - k - 1) := by
  intro hEq
  have horderj : HermiteNodeOrder alpha j < j := horder.trans_lt hkj
  have hboundary := HermiteNodeOrder_boundary_ne alpha horderj
  have hleft : j - k - 1 < j := by omega
  have hblock := hcontig (j - k - 1) j hleft hjN hEq.symm
    (j - HermiteNodeOrder alpha j - 1) (by omega) (by omega)
  exact hboundary (hEq.trans hblock.symm)

theorem HermiteNodeOrder_lt_of_equal_on
    (alpha : ℕ → ℂ) (N : ℕ) (hcontig : ContiguousNodesNatOn alpha N)
    {j k : ℕ} (hjN : j < N) (hkj : k < j)
    (hEq : alpha j = alpha (j - k - 1)) :
    k < HermiteNodeOrder alpha j := by
  by_contra h
  exact HermiteNodeOrder_ne_of_le_on alpha N hcontig hjN
    (Nat.le_of_not_gt h) hkj hEq

theorem HermiteNodeOrder_le_of_ne (alpha : ℕ → ℂ) {j k : ℕ}
    (_hkj : k < j) (hne : alpha j ≠ alpha (j - k - 1)) :
    HermiteNodeOrder alpha j ≤ k := by
  by_contra h
  have heq := HermiteNodeOrder_recent_equal alpha
    (j := j) (r := k) (Nat.lt_of_not_ge h)
  exact hne heq.symm

def HermiteData (alpha f : ℕ → ℂ) (q : Polynomial ℂ) : Prop :=
  ∀ j, f j = ((Polynomial.derivative^[HermiteNodeOrder alpha j]) q).eval (alpha j)

def HermiteDataOn (alpha f : ℕ → ℂ) (q : Polynomial ℂ) (N : ℕ) : Prop :=
  ∀ j, j < N →
    f j = ((Polynomial.derivative^[HermiteNodeOrder alpha j]) q).eval (alpha j)

theorem Hermite_hermiteData_div_factorial
    {alpha f : ℕ → ℂ} {q : Polynomial ℂ}
    (hdata : HermiteData alpha f q) (j : ℕ) :
    f j / (Nat.factorial (HermiteNodeOrder alpha j) : ℂ) =
      (Polynomial.hasseDeriv (HermiteNodeOrder alpha j) q).eval (alpha j) := by
  rw [hdata]
  have hfun := Polynomial.factorial_smul_hasseDeriv
    (R := ℂ) (k := HermiteNodeOrder alpha j)
  have hpoly := congrFun hfun q
  have heval := congrArg (Polynomial.eval (alpha j)) hpoly
  simp only [nsmul_eq_mul] at heval
  have hfac : (Nat.factorial (HermiteNodeOrder alpha j) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (HermiteNodeOrder alpha j)
  apply (div_eq_iff hfac).2
  simpa [mul_comm] using heval.symm

theorem Hermite_hermiteDataOn_div_factorial
    {alpha f : ℕ → ℂ} {q : Polynomial ℂ} {N : ℕ}
    (hdata : HermiteDataOn alpha f q N) {j : ℕ} (hjN : j < N) :
    f j / (Nat.factorial (HermiteNodeOrder alpha j) : ℂ) =
      (Polynomial.hasseDeriv (HermiteNodeOrder alpha j) q).eval (alpha j) := by
  rw [hdata j hjN]
  have hfun := Polynomial.factorial_smul_hasseDeriv
    (R := ℂ) (k := HermiteNodeOrder alpha j)
  have hpoly := congrFun hfun q
  have heval := congrArg (Polynomial.eval (alpha j)) hpoly
  simp only [nsmul_eq_mul] at heval
  have hfac : (Nat.factorial (HermiteNodeOrder alpha j) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (HermiteNodeOrder alpha j)
  apply (div_eq_iff hfac).2
  simpa [mul_comm] using heval.symm

theorem Hermite_divByMonic_mul
    (p q r : Polynomial ℂ) (hq : q.Monic) (hr : r.Monic) :
    (p /ₘ q) /ₘ r = p /ₘ (q * r) := by
  let a := p /ₘ q
  let rq := p %ₘ q
  let b := a /ₘ r
  let rr := a %ₘ r
  let remainder := rq + q * rr
  have hpq : rq + q * a = p := by
    exact Polynomial.modByMonic_add_div p q
  have har : rr + r * b = a := by
    exact Polynomial.modByMonic_add_div a r
  have hreconstruct : remainder + (q * r) * b = p := by
    dsimp [remainder]
    rw [← hpq]
    rw [← har]
    ring
  have hrq : rq.degree < q.degree :=
    Polynomial.degree_modByMonic_lt p hq
  have hrr : rr.degree < r.degree :=
    Polynomial.degree_modByMonic_lt a hr
  have hqne : q.degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr hq.ne_zero
  have hqrr : (q * rr).degree < (q * r).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_mul]
    exact WithBot.add_lt_add_left hqne hrr
  have hqle : q.degree ≤ (q * r).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hq.ne_zero,
      Polynomial.degree_eq_natDegree hr.ne_zero]
    exact_mod_cast Nat.le_add_right q.natDegree r.natDegree
  have hremainder : remainder.degree < (q * r).degree := by
    exact (Polynomial.degree_add_le rq (q * rr)).trans_lt
      (max_lt (hrq.trans_le hqle) hqrr)
  exact (Polynomial.div_modByMonic_unique b remainder (hq.mul hr)
    ⟨hreconstruct, hremainder⟩).1.symm

theorem Hermite_divLinear_eval_of_ne (q : Polynomial ℂ) (a b : ℂ) (hba : b ≠ a) :
    (q /ₘ (Polynomial.X - Polynomial.C a)).eval b =
      (q.eval b - q.eval a) / (b - a) := by
  have h := congrArg (Polynomial.eval b) (Hermite_reconstruct_divByMonic q a)
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X] at h
  apply (eq_div_iff (sub_ne_zero.mpr hba)).2
  rw [h]
  ring

theorem Hermite_divLinear_eval_symm (q : Polynomial ℂ) (a b : ℂ) :
    (q /ₘ (Polynomial.X - Polynomial.C a)).eval b =
      (q /ₘ (Polynomial.X - Polynomial.C b)).eval a := by
  by_cases hab : a = b
  · subst b
    rfl
  rw [Hermite_divLinear_eval_of_ne q a b (Ne.symm hab),
    Hermite_divLinear_eval_of_ne q b a hab]
  have hneg : a - b = -(b - a) := by ring
  rw [hneg, div_neg]
  ring

theorem Hermite_divLinear_comm (q : Polynomial ℂ) (a b : ℂ) :
    (q /ₘ (Polynomial.X - Polynomial.C a)) /ₘ
          (Polynomial.X - Polynomial.C b) =
      (q /ₘ (Polynomial.X - Polynomial.C b)) /ₘ
          (Polynomial.X - Polynomial.C a) := by
  rw [Hermite_divByMonic_mul q _ _ (Polynomial.monic_X_sub_C a)
      (Polynomial.monic_X_sub_C b),
    Hermite_divByMonic_mul q _ _ (Polynomial.monic_X_sub_C b)
      (Polynomial.monic_X_sub_C a), mul_comm]

noncomputable def HermiteListDD (q : Polynomial ℂ) : List ℂ → ℂ
  | [] => 0
  | [a] => q.eval a
  | a :: b :: rest =>
      HermiteListDD (q /ₘ (Polynomial.X - Polynomial.C a)) (b :: rest)

theorem HermiteListDD_perm (q : Polynomial ℂ) {xs ys : List ℂ}
    (hperm : xs.Perm ys) : HermiteListDD q xs = HermiteListDD q ys := by
  induction hperm generalizing q with
  | nil => rfl
  | @cons a xs ys hperm ih =>
      cases xs with
      | nil =>
          rw [← List.Perm.nil_eq hperm]
      | cons b rest =>
          cases ys with
          | nil => simp at hperm
          | cons c rest' =>
              simp only [HermiteListDD]
              exact ih _
  | @swap a b xs =>
      cases xs with
      | nil =>
          simp only [HermiteListDD]
          exact Hermite_divLinear_eval_symm q b a
      | cons c rest =>
          simp only [HermiteListDD]
          rw [Hermite_divLinear_comm]
  | trans hxy hyz ihxy ihyz => exact (ihxy q).trans (ihyz q)

noncomputable def HermiteListQuotient (q : Polynomial ℂ) : List ℂ → Polynomial ℂ
  | [] => q
  | a :: rest =>
      HermiteListQuotient (q /ₘ (Polynomial.X - Polynomial.C a)) rest

theorem HermiteListQuotient_append (q : Polynomial ℂ) (xs ys : List ℂ) :
    HermiteListQuotient q (xs ++ ys) =
      HermiteListQuotient (HermiteListQuotient q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.cons_append, HermiteListQuotient]
      exact ih _

theorem HermiteListDD_append_singleton (q : Polynomial ℂ) (xs : List ℂ) (a : ℂ) :
    HermiteListDD q (xs ++ [a]) = (HermiteListQuotient q xs).eval a := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih =>
      simp only [List.cons_append]
      cases xs with
      | nil => rfl
      | cons c rest =>
          simp only [HermiteListQuotient]
          exact ih _

theorem HermiteListDD_cons_of_ne_nil (q : Polynomial ℂ) (a : ℂ)
    {xs : List ℂ} (hxs : xs ≠ []) :
    HermiteListDD q (a :: xs) =
      HermiteListDD (q /ₘ (Polynomial.X - Polynomial.C a)) xs := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons b rest => rfl

theorem HermiteListQuotient_divLinear_comm (q : Polynomial ℂ)
    (a : ℂ) (xs : List ℂ) :
    HermiteListQuotient (q /ₘ (Polynomial.X - Polynomial.C a)) xs =
      HermiteListQuotient q xs /ₘ (Polynomial.X - Polynomial.C a) := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih =>
      simp only [HermiteListQuotient]
      rw [Hermite_divLinear_comm q a b]
      exact ih _

theorem HermiteListDD_first_last_recurrence (q : Polynomial ℂ)
    (a b : ℂ) (middle : List ℂ) (hba : b ≠ a) :
    HermiteListDD q (a :: (middle ++ [b])) =
      (HermiteListDD q (middle ++ [b]) - HermiteListDD q (a :: middle)) /
        (b - a) := by
  rw [HermiteListDD_cons_of_ne_nil q a (by simp),
    HermiteListDD_append_singleton, HermiteListQuotient_divLinear_comm,
    Hermite_divLinear_eval_of_ne _ a b hba,
    ← HermiteListDD_append_singleton q middle b,
    ← HermiteListDD_append_singleton q middle a]
  congr 2
  apply HermiteListDD_perm q
  simp

def HermiteWindowNodes (alpha : ℕ → ℂ) (start k : ℕ) : List ℂ :=
  (List.range k).map fun r => alpha (start + r)

theorem HermiteWindowNodes_succ (alpha : ℕ → ℂ) (start k : ℕ) :
    HermiteWindowNodes alpha start (k + 1) =
      HermiteWindowNodes alpha start k ++ [alpha (start + k)] := by
  simp [HermiteWindowNodes, List.range_succ]

theorem HermiteWindowNodes_cons (alpha : ℕ → ℂ) (start k : ℕ) :
    HermiteWindowNodes alpha start (k + 1) =
      alpha start :: HermiteWindowNodes alpha (start + 1) k := by
  rw [HermiteWindowNodes, HermiteWindowNodes, List.range_succ_eq_map,
    List.map_cons, List.map_map]
  congr 2
  funext r
  apply congrArg alpha
  omega

theorem HermiteWindowQuotient_eq_list (alpha : ℕ → ℂ) (q : Polynomial ℂ)
    (start k : ℕ) :
    HermiteWindowQuotient alpha start q k =
      HermiteListQuotient q (HermiteWindowNodes alpha start k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [HermiteWindowNodes_succ, HermiteListQuotient_append,
        HermiteWindowQuotient, ih]
      rfl

theorem HermiteWindowDD_eq_list (alpha : ℕ → ℂ) (q : Polynomial ℂ)
    (start k : ℕ) :
    HermiteWindowDD alpha q start k =
      HermiteListDD q (HermiteWindowNodes alpha start (k + 1)) := by
  rw [HermiteWindowNodes_succ, HermiteListDD_append_singleton,
    ← HermiteWindowQuotient_eq_list]
  rfl

theorem HermiteWindowDD_first_last_recurrence (alpha : ℕ → ℂ)
    (q : Polynomial ℂ) (start k : ℕ)
    (hne : alpha (start + k + 1) ≠ alpha start) :
    HermiteWindowDD alpha q start (k + 1) =
      (HermiteWindowDD alpha q (start + 1) k -
          HermiteWindowDD alpha q start k) /
        (alpha (start + k + 1) - alpha start) := by
  have htail : HermiteWindowNodes alpha (start + 1) (k + 1) =
      HermiteWindowNodes alpha (start + 1) k ++ [alpha (start + k + 1)] := by
    rw [HermiteWindowNodes_succ]
    congr 3
    omega
  have hhead : HermiteWindowNodes alpha start (k + 1) =
      alpha start :: HermiteWindowNodes alpha (start + 1) k :=
    HermiteWindowNodes_cons alpha start k
  have hfull : HermiteWindowNodes alpha start ((k + 1) + 1) =
      alpha start ::
        (HermiteWindowNodes alpha (start + 1) k ++ [alpha (start + k + 1)]) := by
    rw [HermiteWindowNodes_cons, htail]
  rw [HermiteWindowDD_eq_list, HermiteWindowDD_eq_list,
    HermiteWindowDD_eq_list, hfull, htail, hhead]
  exact HermiteListDD_first_last_recurrence q _ _ _ hne

theorem HermiteWindowDD_slide_of_block_equal (alpha : ℕ → ℂ)
    (q : Polynomial ℂ) (start k : ℕ)
    (hblock : ∀ m, start ≤ m → m ≤ start + k + 1 →
      alpha m = alpha start) :
    HermiteWindowDD alpha q start k =
      HermiteWindowDD alpha q (start + 1) k := by
  have hrepeat0 : ∀ r, r < k →
      alpha (start + r) = alpha (start + k) := by
    intro r hr
    rw [hblock (start + r) (by omega) (by omega),
      hblock (start + k) (by omega) (by omega)]
  have hrepeat1 : ∀ r, r < k →
      alpha (start + 1 + r) = alpha (start + 1 + k) := by
    intro r hr
    rw [hblock (start + 1 + r) (by omega) (by omega),
      hblock (start + 1 + k) (by omega) (by omega)]
  rw [Hermite_repeated_windowDD_eq_hasse alpha q start k hrepeat0,
    Hermite_repeated_windowDD_eq_hasse alpha q (start + 1) k hrepeat1,
    hblock (start + k) (by omega) (by omega),
    hblock (start + 1 + k) (by omega) (by omega)]

theorem Hermite_confluentTable_eq_windowDD
    (alpha f : ℕ → ℂ) (q : Polynomial ℂ)
    (N : ℕ) (hcontig : ContiguousNodesNatOn alpha N)
    (hdata : HermiteDataOn alpha f q N) :
    ∀ k j, j < N → k ≤ j → HermiteNodeOrder alpha j ≤ k →
      ConfluentDividedDifferenceTable alpha f k j =
        HermiteWindowDD alpha q (j - k) k := by
  intro k
  induction k with
  | zero =>
      intro j _hjN _hkj horder
      have horder0 : HermiteNodeOrder alpha j = 0 :=
        Nat.eq_zero_of_le_zero horder
      rw [ConfluentDividedDifferenceTable, hdata j _hjN, horder0]
      simp [HermiteWindowDD, HermiteWindowQuotient]
  | succ k ih =>
      have hsaved : ∀ t, k ≤ t →
          t < N →
          ConfluentDividedDifferenceTable alpha f k
              (StageILastSaved alpha k t) =
            HermiteWindowDD alpha q (t - k) k := by
        intro t hkt htN
        induction t, hkt using Nat.le_induction with
        | base =>
            rw [StageILastSaved_eq_k_of_le alpha k k le_rfl]
            simpa using ih k htN le_rfl (HermiteNodeOrder_le alpha k)
        | succ t hkt hsaved =>
            simp only [StageILastSaved]
            rw [ite_eq_right (by omega : ¬t + 1 ≤ k)]
            by_cases heq : alpha (t + 1) = alpha (t + 1 - k - 1)
            · rw [ite_eq_left heq, hsaved (by omega)]
              have heq' : alpha (t - k) = alpha (t + 1) := by
                have hindex : t + 1 - k - 1 = t - k := by omega
                rw [hindex] at heq
                exact heq.symm
              have hblock : ∀ m, t - k ≤ m → m ≤ t - k + k + 1 →
                  alpha m = alpha (t - k) := by
                intro m hmleft hmright
                exact hcontig (t - k) (t + 1) (by omega) htN heq' m hmleft
                  (by omega)
              have hshift : t - k + 1 = t + 1 - k := by omega
              rw [← hshift]
              exact HermiteWindowDD_slide_of_block_equal alpha q (t - k) k hblock
            · rw [ite_eq_right heq]
              exact ih (t + 1) htN (by omega)
                (HermiteNodeOrder_le_of_ne alpha (by omega) heq)
      intro j hjN hkj horder
      rw [ConfluentDividedDifferenceTable]
      rw [ite_eq_right (by omega : ¬j ≤ k)]
      by_cases heq : alpha j = alpha (j - k - 1)
      · rw [ite_eq_left heq]
        have hordergt : k < HermiteNodeOrder alpha j :=
          HermiteNodeOrder_lt_of_equal_on alpha N hcontig hjN (by omega) heq
        have hordereq : HermiteNodeOrder alpha j = k + 1 := by omega
        have hfac := Hermite_hermiteDataOn_div_factorial hdata hjN
        have hrepeat : ∀ r, r < k + 1 →
            alpha (j - k - 1 + r) = alpha (j - k - 1 + (k + 1)) := by
          intro r hr
          have hleft := hcontig (j - k - 1) j (by omega) hjN heq.symm
          calc
            alpha (j - k - 1 + r) = alpha (j - k - 1) :=
              hleft _ (by omega) (by omega)
            _ = alpha (j - k - 1 + (k + 1)) :=
              (hleft _ (by omega) (by omega)).symm
        calc
          f j / (Nat.factorial (k + 1) : ℂ) =
              (Polynomial.hasseDeriv (k + 1) q).eval (alpha j) := by
                simpa [hordereq] using hfac
          _ = HermiteWindowDD alpha q (j - (k + 1)) (k + 1) := by
                rw [show j - (k + 1) = j - k - 1 by omega,
                  Hermite_repeated_windowDD_eq_hasse alpha q
                  (j - k - 1) (k + 1) hrepeat]
                congr 2
                omega
      · rw [ite_eq_right heq, ih j hjN (by omega)
            (HermiteNodeOrder_le_of_ne alpha (by omega) heq),
          hsaved (j - 1) (by omega) (by omega)]
        have hrec := HermiteWindowDD_first_last_recurrence alpha q
          (j - k - 1) k (by
            intro h
            rw [show j - k - 1 + k + 1 = j by omega] at h
            exact heq h)
        have h0 : j - (k + 1) = j - k - 1 := by omega
        have h2 : j - k - 1 = j - 1 - k := by omega
        have h1 : j - 1 - k + 1 = j - k := by omega
        have h3 : j - 1 - k + k + 1 = j := by omega
        simpa only [h0, h2, h1, h3] using hrec.symm

theorem HermiteWindowQuotient_natDegree (alpha : ℕ → ℂ)
    (q : Polynomial ℂ) (start k : ℕ) :
    (HermiteWindowQuotient alpha start q k).natDegree = q.natDegree - k := by
  induction k with
  | zero => simp [HermiteWindowQuotient]
  | succ k ih =>
      rw [HermiteWindowQuotient,
        Polynomial.natDegree_divByMonic _
          (Polynomial.monic_X_sub_C (alpha (start + k))),
        Polynomial.natDegree_X_sub_C, ih]
      omega

theorem HermiteWindowQuotient_eq_zero_of_natDegree_lt
    (alpha : ℕ → ℂ) (q : Polynomial ℂ) (start count : ℕ)
    (hdegree : q.natDegree < count) :
    HermiteWindowQuotient alpha start q count = 0 := by
  cases count with
  | zero => omega
  | succ k =>
      rw [HermiteWindowQuotient]
      apply (Polynomial.divByMonic_eq_zero_iff
        (Polynomial.monic_X_sub_C (alpha (start + k)))).2
      apply Polynomial.degree_lt_degree
      rw [Polynomial.natDegree_X_sub_C,
        HermiteWindowQuotient_natDegree]
      omega

theorem Hermite_newtonPrefixTail_windowQuotient
    (alpha : ℕ → ℂ) (q : Polynomial ℂ) (count : ℕ) :
    NewtonPrefixTail alpha (fun i => HermiteWindowDD alpha q 0 i)
        0 count (HermiteWindowQuotient alpha 0 q count) = q := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [NewtonPrefixTail_append]
      have htail :
          Polynomial.C (HermiteWindowDD alpha q 0 count) +
              (Polynomial.X - Polynomial.C (alpha count)) *
                HermiteWindowQuotient alpha 0 q (count + 1) =
            HermiteWindowQuotient alpha 0 q count := by
        simpa [HermiteWindowDD, HermiteWindowQuotient] using
          (Hermite_reconstruct_divByMonic
            (HermiteWindowQuotient alpha 0 q count) (alpha count)).symm
      simp only [Nat.zero_add]
      rw [htail]
      exact ih

theorem Hermite_newtonNest_windowDD_eq
    (alpha : ℕ → ℂ) (q : Polynomial ℂ) (n : ℕ)
    (hdegree : q.natDegree < n + 1) :
    NewtonPolynomialNest
        (List.ofFn fun i : Fin (n + 1) =>
          (alpha i, HermiteWindowDD alpha q 0 i)) = q := by
  let c : ℕ → ℂ := fun i => HermiteWindowDD alpha q 0 i
  have hzero : HermiteWindowQuotient alpha 0 q (n + 1) = 0 :=
    HermiteWindowQuotient_eq_zero_of_natDegree_lt alpha q 0 (n + 1) hdegree
  have hreconstruct := Hermite_newtonPrefixTail_windowQuotient alpha q (n + 1)
  rw [hzero] at hreconstruct
  have hnest := NewtonPrefixTail_eq_nest alpha c 0 n
  calc
    NewtonPolynomialNest
          (List.ofFn fun i : Fin (n + 1) =>
            (alpha i, HermiteWindowDD alpha q 0 i)) =
        NewtonPrefixTail alpha c 0 n (Polynomial.C (c n)) := by
          simpa [c] using hnest.symm
    _ = NewtonPrefixTail alpha c 0 (n + 1) 0 := by
          rw [NewtonPrefixTail_append]
          simp
    _ = q := by simpa [c] using hreconstruct

theorem Hermite_confluentTable_newtonNest_eq
    (alpha f : ℕ → ℂ) (q : Polynomial ℂ) (N : ℕ)
    (hcontig : ContiguousNodesNatOn alpha N)
    (hdata : HermiteDataOn alpha f q N) (n : ℕ) (hnN : n < N)
    (hdegree : q.natDegree < n + 1) :
    NewtonPolynomialNest
        (List.ofFn fun i : Fin (n + 1) =>
          (alpha i,
            ConfluentDividedDifferenceTable alpha f i i)) = q := by
  rw [← Hermite_newtonNest_windowDD_eq alpha q n hdegree]
  apply congrArg NewtonPolynomialNest
  apply List.ofFn_inj.mpr
  funext i
  congr 2
  simpa using (Hermite_confluentTable_eq_windowDD alpha f q N hcontig hdata
    i i (by omega) le_rfl (HermiteNodeOrder_le alpha i))

theorem Hermite_recurrence_natDegree_leadingCoeff
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (j : ℕ) :
    (p j).natDegree = j ∧ (p j).leadingCoeff ≠ 0 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [hp.1]
  | one =>
      rw [hp.2.1]
      constructor
      · rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (htheta 0))
            (Polynomial.X_sub_C_ne_zero (beta 0)),
          Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
      · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_X_sub_C, mul_one]
        exact htheta 0
  | more j hj hsj =>
      rw [hp.2.2 j]
      let a := Polynomial.C (theta (j + 1)) *
        (Polynomial.X - Polynomial.C (beta (j + 1))) * p (j + 1)
      let b := Polynomial.C (gamma (j + 1)) * p j
      have ha0 : a ≠ 0 := by
        apply mul_ne_zero
        · exact mul_ne_zero (Polynomial.C_ne_zero.mpr (htheta (j + 1)))
            (Polynomial.X_sub_C_ne_zero _)
        · exact Polynomial.leadingCoeff_ne_zero.mp hsj.2
      have hadegree : a.natDegree = j + 2 := by
        simp only [a]
        rw [Polynomial.natDegree_mul
            (mul_ne_zero (Polynomial.C_ne_zero.mpr (htheta (j + 1)))
              (Polynomial.X_sub_C_ne_zero _))
            (Polynomial.leadingCoeff_ne_zero.mp hsj.2),
          Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (htheta (j + 1)))
            (Polynomial.X_sub_C_ne_zero _),
          Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C, hsj.1]
        omega
      have hbdegree : b.natDegree ≤ j := by
        exact (Polynomial.natDegree_C_mul_le _ _).trans_eq hj.1
      have hba : b.natDegree < a.natDegree := by omega
      have hlca : a.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr ha0
      change (a - b).natDegree = j + 2 ∧ (a - b).leadingCoeff ≠ 0
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hba,
        Polynomial.leadingCoeff_sub_of_degree_lt
          (Polynomial.degree_lt_degree hba)]
      exact ⟨hadegree, hlca⟩

noncomputable def HermiteBasisCoefficientMatrix {N : ℕ}
    (p : Fin N → Polynomial ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (p j).coeff i

theorem Hermite_basisCoefficientMatrix_upperTriangular
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (N : ℕ) :
    Matrix.BlockTriangular
      (HermiteBasisCoefficientMatrix (fun i : Fin N => p i)) id := by
  intro i j hji
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [(Hermite_recurrence_natDegree_leadingCoeff hp htheta j).1]
  change (j : ℕ) < (i : ℕ) at hji
  exact hji

theorem Hermite_basisCoefficientMatrix_diagonal_ne_zero
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {N : ℕ} (i : Fin N) :
    HermiteBasisCoefficientMatrix (fun j : Fin N => p j) i i ≠ 0 := by
  have h := Hermite_recurrence_natDegree_leadingCoeff hp htheta (i : ℕ)
  simpa [HermiteBasisCoefficientMatrix, Polynomial.leadingCoeff, h.1] using h.2

theorem Hermite_basisCoefficientMatrix_det_ne_zero
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (N : ℕ) :
    (HermiteBasisCoefficientMatrix (fun i : Fin N => p i)).det ≠ 0 := by
  rw [Matrix.det_of_upperTriangular
    (Hermite_basisCoefficientMatrix_upperTriangular hp htheta N)]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _hi
  exact Hermite_basisCoefficientMatrix_diagonal_ne_zero hp htheta i

theorem Hermite_basisCoefficientMatrix_mulVec_apply
    {N : ℕ} (p : Fin N → Polynomial ℂ) (a : Fin N → ℂ) (i : Fin N) :
    (HermiteBasisCoefficientMatrix p).mulVec a i =
      (BasisExpansion p a).coeff i := by
  simp [HermiteBasisCoefficientMatrix, Matrix.mulVec, dotProduct,
    BasisExpansion,
    mul_comm]

theorem Hermite_basisExpansion_injective
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) (N : ℕ) :
    Function.Injective
      (BasisExpansion (fun i : Fin N => p i)) := by
  have hdet := Hermite_basisCoefficientMatrix_det_ne_zero hp htheta N
  have hunit : IsUnit
      (HermiteBasisCoefficientMatrix (fun i : Fin N => p i)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective
      (HermiteBasisCoefficientMatrix (fun i : Fin N => p i)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  intro a b hab
  apply hinj
  funext i
  rw [Hermite_basisCoefficientMatrix_mulVec_apply,
    Hermite_basisCoefficientMatrix_mulVec_apply, hab]

noncomputable def HermiteFiniteNodeOrder {N : ℕ}
    (alpha : Fin N → ℂ) (j : Fin N) : ℕ :=
  HermiteNodeOrder (finExtend alpha) j

noncomputable def HermiteConfluentVandermondeLike {N : ℕ}
    (p : Fin N → Polynomial ℂ) (alpha : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    ((Polynomial.derivative^[HermiteFiniteNodeOrder alpha j]) (p i)).eval (alpha j)

theorem Hermite_confluentVandermondeLike_transpose_mulVec_apply
    {N : ℕ} (p : Fin N → Polynomial ℂ) (alpha a : Fin N → ℂ)
    (j : Fin N) :
    (HermiteConfluentVandermondeLike p alpha).transpose.mulVec a j =
      ((Polynomial.derivative^[HermiteFiniteNodeOrder alpha j])
        (BasisExpansion p a)).eval (alpha j) := by
  simp only [HermiteConfluentVandermondeLike, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, BasisExpansion,
    Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

theorem Hermite_basisExpansion_natDegree_lt
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ} (a : Fin (n + 1) → ℂ) :
    (BasisExpansion (fun i : Fin (n + 1) => p i) a).natDegree < n + 1 := by
  unfold BasisExpansion
  apply lt_of_le_of_lt
    (Polynomial.natDegree_sum_le_of_forall_le
      (s := Finset.univ)
      (fun i : Fin (n + 1) => Polynomial.C (a i) * p i) (n := n) ?_)
    (Nat.lt_succ_self n)
  intro i _hi
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [(Hermite_recurrence_natDegree_leadingCoeff hp htheta i).1]; omega)

theorem hermite_Printed_recovers_confluent_data
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha)
    (a : Fin (n + 1) → ℂ) :
    vandermondeFactorizationPrinted theta beta gamma alpha
        ((HermiteConfluentVandermondeLike
          (fun i : Fin (n + 1) => p i) alpha).transpose.mulVec a) = a := by
  let pfin : Fin (n + 1) → Polynomial ℂ := fun i => p i
  let P := HermiteConfluentVandermondeLike pfin alpha
  let f : Fin (n + 1) → ℂ := P.transpose.mulVec a
  let q := BasisExpansion pfin a
  have hdata : HermiteDataOn
      (finExtend alpha) (finExtend f) q (n + 1) := by
    intro j hj
    let jf : Fin (n + 1) := ⟨j, hj⟩
    have hm := Hermite_confluentVandermondeLike_transpose_mulVec_apply
      pfin alpha a jf
    have hmf : f jf =
        ((Polynomial.derivative^[HermiteFiniteNodeOrder alpha jf]) q).eval
          (alpha jf) := by
      simpa [f, P, q] using hm
    calc
      finExtend f j = f jf := FinExtend_apply f jf
      _ = ((Polynomial.derivative^[HermiteFiniteNodeOrder alpha jf]) q).eval
            (alpha jf) := hmf
      _ = ((Polynomial.derivative^[HermiteNodeOrder (finExtend alpha) j]) q).eval
            (finExtend alpha j) := by
              rw [FinExtend_apply alpha jf]
              rfl
  have hdegree : q.natDegree < n + 1 := by
    simpa [q, pfin] using Hermite_basisExpansion_natDegree_lt hp htheta a
  have hinterp := Hermite_confluentTable_newtonNest_eq
    (finExtend alpha) (finExtend f) q (n + 1)
    (FinExtend_contiguousNodesNatOn hcontig) hdata n (by omega) hdegree
  have htable :
      NewtonPolynomialNest
          (List.ofFn fun i : Fin (n + 1) =>
            (alpha i,
              ConfluentDividedDifferenceTable
                (finExtend alpha) (finExtend f) i i)) = q := by
    simpa using hinterp
  have hstage :
      NewtonPolynomialNest
          (List.ofFn fun i : Fin (n + 1) =>
            (alpha i, stageIFin alpha f n i)) = q := by
    rw [← htable]
    apply congrArg NewtonPolynomialNest
    apply List.ofFn_inj.mpr
    funext i
    congr 2
    exact stageIFin_eq_confluent_diagonal
      alpha f hcontig i
  have hpoly := printed_newton_invariant
    hp htheta alpha f
  rw [hstage] at hpoly
  apply Hermite_basisExpansion_injective hp htheta (n + 1)
  simpa [pfin, q, f, P] using hpoly

theorem hermite_product_mul_confluentTranspose
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha) :
    factorProduct theta beta gamma alpha *
        (HermiteConfluentVandermondeLike
          (fun i : Fin (n + 1) => p i) alpha).transpose = 1 := by
  let A := factorProduct theta beta gamma alpha *
    (HermiteConfluentVandermondeLike
      (fun i : Fin (n + 1) => p i) alpha).transpose
  have hact : ∀ a : Fin (n + 1) → ℂ, A.mulVec a = a := by
    intro a
    change (factorProduct theta beta gamma alpha *
      (HermiteConfluentVandermondeLike
        (fun i : Fin (n + 1) => p i) alpha).transpose).mulVec a = a
    rw [← Matrix.mulVec_mulVec,
      algorithm_product]
    exact hermite_Printed_recovers_confluent_data
      hp htheta alpha hcontig a
  apply Matrix.ext
  intro i j
  have h := congrFun (hact (Pi.single j 1)) i
  simpa [A, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Pi.single_apply, eq_comm] using h

theorem hermite_inverse
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha) :
    factorProduct theta beta gamma alpha =
      (HermiteConfluentVandermondeLike
        (fun i : Fin (n + 1) => p i) alpha).transpose⁻¹ := by
  exact (Matrix.inv_eq_left_inv
    (hermite_product_mul_confluentTranspose hp htheta alpha hcontig)).symm

/-- Final-solve form of the algorithm: under the source ordering assumption
, the literal two-stage loop solves the confluent transposed system. -/
theorem hermite_Printed_solve
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha)
    (f : Fin (n + 1) → ℂ) :
    (HermiteConfluentVandermondeLike
        (fun i : Fin (n + 1) => p i) alpha).transpose.mulVec
        (vandermondeFactorizationPrinted theta beta gamma alpha f) = f := by
  rw [← algorithm_product]
  rw [Matrix.mulVec_mulVec]
  rw [mul_eq_one_comm.mpr
    (hermite_product_mul_confluentTranspose
      hp htheta alpha hcontig)]
  exact Matrix.one_mulVec f

/-- Factor-transpose realization of the primal derived from
The earlier natural-indexed definitions retain the literal
printed in-place loop; this finite realization exposes its mathematical factor
action directly. -/
noncomputable def vandermondeFactorized
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha b : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  (factorProduct theta beta gamma alpha).transpose.mulVec b

/-- Final-solve theorem for the factor-transpose realization of Algorithm
22.3: it solves the primal confluent Vandermonde-like system. -/
theorem hermite_Factorized_solve
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha)
    (b : Fin (n + 1) → ℂ) :
    (HermiteConfluentVandermondeLike
        (fun i : Fin (n + 1) => p i) alpha).mulVec
        (vandermondeFactorized theta beta gamma alpha b) = b := by
  have hleft := hermite_product_mul_confluentTranspose
    hp htheta alpha hcontig
  have hright :
      HermiteConfluentVandermondeLike
          (fun i : Fin (n + 1) => p i) alpha *
        (factorProduct theta beta gamma alpha).transpose = 1 := by
    have ht := congrArg Matrix.transpose hleft
    simpa [Matrix.transpose_mul] using ht
  rw [vandermondeFactorized, Matrix.mulVec_mulVec, hright,
    Matrix.one_mulVec]


/-! ### Literal executor bridge

The lemmas below derive both transpose-factor stages from the separately
implemented source loop.  In particular, the Stage-II invariant accounts for
the printed `xlast` carry across repeated-node branches. -/

theorem stageIInner_apply
    (theta beta gamma alpha : ℕ → ℂ) (k count : ℕ)
    (d : ℕ → ℂ) (m : ℕ) :
    stageIInner theta beta gamma alpha k count d m =
      if k + 2 ≤ m ∧ m ≤ k + count then
        (gamma (m - k - 1) / theta (m - k - 1)) * d (m - 2) +
          (beta (m - k - 1) - alpha k) * d (m - 1) +
          d m / theta (m - k - 1)
      else d m := by
  induction count using Nat.twoStepInduction generalizing d m with
  | zero =>
      simp only [stageIInner]
      rw [ite_eq_right (by omega : ¬(k + 2 ≤ m ∧ m ≤ k + 0))]
  | one =>
      simp only [stageIInner]
      rw [ite_eq_right (by omega : ¬(k + 2 ≤ m ∧ m ≤ k + 1))]
  | more c ih ih1 =>
      simp only [stageIInner]
      let d' := Function.update d (k + (c + 2))
        ((gamma (c + 2 - 1) / theta (c + 2 - 1)) * d (k + (c + 2) - 2) +
          (beta (c + 2 - 1) - alpha k) * d (k + (c + 2) - 1) +
          d (k + (c + 2)) / theta (c + 2 - 1))
      change stageIInner theta beta gamma alpha k
          (c + 1) d' m = _
      rw [ih1 d' m]
      by_cases htop : m = k + (c + 2)
      · rw [ite_eq_right (by omega : ¬(k + 2 ≤ m ∧ m ≤ k + (c + 1)))]
        rw [ite_eq_left (by omega : k + 2 ≤ m ∧ m ≤ k + (c + 2))]
        subst m
        simp [d']
      · by_cases hactive : k + 2 ≤ m ∧ m ≤ k + (c + 1)
        · rw [ite_eq_left hactive, ite_eq_left (by omega : k + 2 ≤ m ∧ m ≤ k + (c + 2))]
          have hm0 : m ≠ k + (c + 2) := by omega
          have hm1 : m - 1 ≠ k + (c + 2) := by omega
          have hm2 : m - 2 ≠ k + (c + 2) := by omega
          simp [d', hm0, hm1, hm2]
        · rw [ite_eq_right hactive, ite_eq_right (by omega : ¬(k + 2 ≤ m ∧ m ≤ k + (c + 2)))]
          simp [d', htop]

noncomputable def stageISweep
    (theta beta gamma alpha : ℕ → ℂ) (n k : ℕ)
    (d : ℕ → ℂ) : ℕ → ℂ :=
  let swept := stageIInner
    theta beta gamma alpha k (n - k) d
  Function.update swept (k + 1)
    ((beta 0 - alpha k) * swept k + swept (k + 1) / theta 0)

theorem stageIIUpperFactor_transpose_mulVec_apply
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha b : Fin (n + 1) → ℂ) (k : ℕ) (hk : k < n)
    (i : Fin (n + 1)) :
    (StageIIUpperFactor theta beta gamma alpha k).transpose.mulVec b i =
      if (i : ℕ) ≤ k then b i
      else if (i : ℕ) = k + 1 then
        (beta 0 - finExtend alpha k) * finExtend b k +
          finExtend b (k + 1) / theta 0
      else
        (gamma ((i : ℕ) - k - 1) / theta ((i : ℕ) - k - 1)) *
            finExtend b ((i : ℕ) - 2) +
          (beta ((i : ℕ) - k - 1) - finExtend alpha k) *
            finExtend b ((i : ℕ) - 1) +
          finExtend b i / theta ((i : ℕ) - k - 1) := by
  classical
  rw [Matrix.mulVec]
  simp only [dotProduct, Matrix.transpose_apply, StageIIUpperFactor,
    LinearMap.toMatrix'_apply, StageIIUpperLinear]
  by_cases hi0 : (i : ℕ) ≤ k
  · rw [ite_eq_left hi0]
    calc
      _ = ∑ x : Fin (n + 1), if x = i then b x else 0 := by
        apply Finset.sum_congr rfl
        intro x _hx
        change printedStageIIStep theta beta gamma
            (finExtend alpha) n k
            (finExtend (Pi.single i 1)) x * b x = _
        simp only [printedStageIIStep]
        split_ifs with hxk hinterior hlast hn
        all_goals
          simp only [FinExtend_single]
          split_ifs <;> subst_vars
        all_goals try omega
        all_goals simp
      _ = b i := by simp
  · rw [ite_eq_right hi0]
    by_cases hi1 : (i : ℕ) = k + 1
    · rw [ite_eq_left hi1]
      let kf : Fin (n + 1) := ⟨k, by omega⟩
      let k1f : Fin (n + 1) := ⟨k + 1, by omega⟩
      calc
        _ = ∑ x : Fin (n + 1),
              if x = kf then
                (beta 0 - finExtend alpha k) * b x
              else if x = k1f then b x / theta 0 else 0 := by
          apply Finset.sum_congr rfl
          intro x _hx
          change printedStageIIStep theta beta gamma
              (finExtend alpha) n k
              (finExtend (Pi.single i 1)) x * b x = _
          simp only [printedStageIIStep]
          split_ifs
          all_goals dsimp [kf, k1f] at *
          all_goals simp only [Fin.ext_iff] at *
          all_goals simp only [FinExtend_single]
          all_goals split_ifs <;> subst_vars
          all_goals try omega
          all_goals simp
          all_goals
            rw [div_eq_mul_inv, mul_comm (b x)]
            apply congrArg (fun z : ℂ => z * b x)
            apply congrArg Inv.inv
            apply congrArg theta
            omega
        _ = (beta 0 - finExtend alpha k) * finExtend b k +
              finExtend b (k + 1) / theta 0 := by
          have hkf_ne : kf ≠ k1f := by
            simp [kf, k1f, Fin.ext_iff]
          calc
            _ = (∑ x : Fin (n + 1),
                    if x = kf then
                      (beta 0 - finExtend alpha k) * b x else 0) +
                  ∑ x : Fin (n + 1),
                    if x = k1f then b x / theta 0 else 0 := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro x _hx
                by_cases hx : x = kf
                · subst x
                  simp [hkf_ne]
                · simp [hx]
            _ = (beta 0 - finExtend alpha k) * b kf +
                  b k1f / theta 0 := by
                rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
            _ = _ := by
                have hkle : k ≤ n := Nat.le_of_lt hk
                simp [kf, k1f, finExtend, hkle, hk]
    · rw [ite_eq_right hi1]
      have hi2 : k + 2 ≤ (i : ℕ) := by omega
      let im2 : Fin (n + 1) := ⟨(i : ℕ) - 2, by omega⟩
      let im1 : Fin (n + 1) := ⟨(i : ℕ) - 1, by omega⟩
      let r := (i : ℕ) - k - 1
      calc
        _ = ∑ x : Fin (n + 1),
              if x = im2 then (gamma r / theta r) * b x
              else if x = im1 then
                (beta r - finExtend alpha k) * b x
              else if x = i then b x / theta r else 0 := by
          apply Finset.sum_congr rfl
          intro x _hx
          change printedStageIIStep theta beta gamma
              (finExtend alpha) n k
              (finExtend (Pi.single i 1)) x * b x = _
          simp only [printedStageIIStep]
          split_ifs
          all_goals dsimp [im2, im1, r] at *
          all_goals simp only [Fin.ext_iff] at *
          all_goals simp only [FinExtend_single]
          all_goals split_ifs <;> subst_vars
          all_goals try omega
          all_goals simp
          all_goals try ring
          all_goals first
            | left
              apply congrArg beta
              omega
            | left
              apply congrArg₂ (· * ·)
              · apply congrArg gamma
                omega
              · apply congrArg Inv.inv
                apply congrArg theta
                omega
            | rw [mul_comm]
              apply congrArg (fun z : ℂ => b x * z)
              apply congrArg Inv.inv
              apply congrArg theta
              omega
        _ = (gamma r / theta r) * finExtend b ((i : ℕ) - 2) +
              (beta r - finExtend alpha k) *
                  finExtend b ((i : ℕ) - 1) +
                finExtend b i / theta r := by
          have him2_ne_im1 : im2 ≠ im1 := by
            simp [im2, im1, Fin.ext_iff]
            omega
          have him2_ne_i : im2 ≠ i := by
            simp [im2, Fin.ext_iff]
            omega
          have him1_ne_i : im1 ≠ i := by
            simp [im1, Fin.ext_iff]
            omega
          calc
            _ = (∑ x : Fin (n + 1),
                    if x = im2 then (gamma r / theta r) * b x else 0) +
                  (∑ x : Fin (n + 1),
                    if x = im1 then
                      (beta r - finExtend alpha k) * b x else 0) +
                  ∑ x : Fin (n + 1),
                    if x = i then b x / theta r else 0 := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro x _hx
                by_cases hx2 : x = im2
                · subst x
                  simp [him2_ne_im1, him2_ne_i]
                · by_cases hx1 : x = im1
                  · subst x
                    simp [hx2, him1_ne_i]
                  · simp [hx2, hx1]
            _ = (gamma r / theta r) * b im2 +
                  (beta r - finExtend alpha k) * b im1 +
                    b i / theta r := by
                rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq',
                  Fintype.sum_ite_eq']
            _ = _ := by
                have hb2 : finExtend b ((i : ℕ) - 2) = b im2 := by
                  change finExtend b (im2 : ℕ) = b im2
                  exact FinExtend_apply b im2
                have hb1 : finExtend b ((i : ℕ) - 1) = b im1 := by
                  change finExtend b (im1 : ℕ) = b im1
                  exact FinExtend_apply b im1
                rw [hb2, hb1, FinExtend_apply b i]

theorem stageISweep_eq_upper_transpose_mulVec
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha b : Fin (n + 1) → ℂ) (k : ℕ) (hk : k < n) :
    (fun i : Fin (n + 1) =>
        stageISweep theta beta gamma (finExtend alpha) n k
          (finExtend b) i) =
      (StageIIUpperFactor theta beta gamma alpha k).transpose.mulVec b := by
  funext i
  rw [stageIIUpperFactor_transpose_mulVec_apply theta beta gamma alpha b k hk i]
  by_cases hi0 : (i : ℕ) ≤ k
  · rw [ite_eq_left hi0]
    have hik1 : (i : ℕ) ≠ k + 1 := by omega
    have hnot : ¬(k + 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + (n - k)) := by omega
    simp [stageISweep, stageIInner_apply, hik1,
      hnot, FinExtend_apply]
  · rw [ite_eq_right hi0]
    by_cases hi1 : (i : ℕ) = k + 1
    · rw [ite_eq_left hi1]
      have hknot : ¬(k + 2 ≤ k ∧ k ≤ k + (n - k)) := by omega
      have hk1not : ¬(k + 2 ≤ k + 1 ∧ k + 1 ≤ k + (n - k)) := by omega
      simp [stageISweep, stageIInner_apply, hi1,
        finExtend]
    · rw [ite_eq_right hi1]
      have hi2 : k + 2 ≤ (i : ℕ) := by omega
      have hkn : k ≤ n := Nat.le_of_lt hk
      have htop : (i : ℕ) ≤ k + (n - k) := by omega
      have hik1 : (i : ℕ) ≠ k + 1 := by omega
      simp [stageISweep, stageIInner_apply, hi2, htop, hik1,
        FinExtend_apply]

theorem stageISweep_restrict_eq_upper_transpose_mulVec
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (d : ℕ → ℂ) (k : ℕ) (hk : k < n) :
    (fun i : Fin (n + 1) =>
        stageISweep theta beta gamma (finExtend alpha) n k d i) =
      (StageIIUpperFactor theta beta gamma alpha k).transpose.mulVec
        (fun i => d i) := by
  funext i
  rw [stageIIUpperFactor_transpose_mulVec_apply theta beta gamma alpha
    (fun i => d i) k hk i]
  by_cases hi0 : (i : ℕ) ≤ k
  · rw [ite_eq_left hi0]
    have hik1 : (i : ℕ) ≠ k + 1 := by omega
    have hnot : ¬(k + 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k + (n - k)) := by omega
    simp [stageISweep, stageIInner_apply, hik1, hnot]
  · rw [ite_eq_right hi0]
    by_cases hi1 : (i : ℕ) = k + 1
    · rw [ite_eq_left hi1]
      have ha : finExtend alpha k = alpha ⟨k, by omega⟩ := by
        simp [finExtend, show k < n + 1 by omega]
      have hd0 : finExtend (fun q : Fin (n + 1) => d q) k = d k := by
        simp [finExtend, show k < n + 1 by omega]
      have hd1 : finExtend (fun q : Fin (n + 1) => d q) (k + 1) =
          d (k + 1) := by
        simp [finExtend, show k + 1 < n + 1 by omega]
      simp [stageISweep, stageIInner_apply, hi1,
        ha, hd0, hd1]
    · rw [ite_eq_right hi1]
      have hi2 : k + 2 ≤ (i : ℕ) := by omega
      have hkn : k ≤ n := Nat.le_of_lt hk
      have htop : (i : ℕ) ≤ k + (n - k) := by omega
      have hik1 : (i : ℕ) ≠ k + 1 := by omega
      have ha : finExtend alpha k = alpha ⟨k, by omega⟩ := by
        simp [finExtend, show k < n + 1 by omega]
      have hd2 : finExtend (fun q : Fin (n + 1) => d q)
          ((i : ℕ) - 2) = d ((i : ℕ) - 2) := by
        simp [finExtend, show (i : ℕ) - 2 < n + 1 by omega]
      have hd1 : finExtend (fun q : Fin (n + 1) => d q)
          ((i : ℕ) - 1) = d ((i : ℕ) - 1) := by
        simp [finExtend, show (i : ℕ) - 1 < n + 1 by omega]
      have hdi : finExtend (fun q : Fin (n + 1) => d q) i = d i := by
        exact FinExtend_apply _ i
      simp [stageISweep, stageIInner_apply, hi2, htop, hik1,
        ha, hd2, hd1, hdi]

theorem stageIOuter_restrict_eq_upperProduct_transpose_mulVec
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (steps : ℕ) (hsteps : steps ≤ n)
    (d : ℕ → ℂ) :
    (fun i : Fin (n + 1) =>
        stageIOuter theta beta gamma
          (finExtend alpha) n steps d i) =
      (StageIIUpperProduct theta beta gamma alpha steps).transpose.mulVec
        (fun i => d i) := by
  induction steps generalizing d with
  | zero =>
      simp [stageIOuter, StageIIUpperProduct]
  | succ k ih =>
      let previous := stageIOuter theta beta gamma
        (finExtend alpha) n k d
      change (fun i : Fin (n + 1) =>
          stageISweep theta beta gamma (finExtend alpha) n k
            previous i) = _
      rw [stageISweep_restrict_eq_upper_transpose_mulVec
        theta beta gamma alpha previous k (by omega)]
      rw [ih (by omega) d]
      rw [StageIIUpperProduct, Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec]

theorem stageI_eq_outer
    (theta beta gamma alpha : ℕ → ℂ) (n : ℕ) (d : ℕ → ℂ) :
    vandermondeStageI theta beta gamma alpha n d =
      stageIOuter theta beta gamma alpha n n d := by
  cases n with
  | zero =>
      simp [vandermondeStageI, stageIOuter]
  | succ m =>
      simp [vandermondeStageI, stageIOuter,
        stageIInner]

theorem stageI_restrict_eq_upperProduct_transpose_mulVec
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha b : Fin (n + 1) → ℂ) :
    (fun i : Fin (n + 1) =>
        vandermondeStageI theta beta gamma
          (finExtend alpha) n (finExtend b) i) =
      (StageIIUpperProduct theta beta gamma alpha n).transpose.mulVec b := by
  rw [stageI_eq_outer]
  rw [stageIOuter_restrict_eq_upperProduct_transpose_mulVec
    theta beta gamma alpha n le_rfl (finExtend b)]
  congr 1
  funext i
  exact FinExtend_apply b i

noncomputable def stageIISweep
    (alpha : ℕ → ℂ) (k count : ℕ) (x : ℕ → ℂ) (xlast : ℂ) : ℕ → ℂ :=
  let result := stageIIInner alpha k count x xlast
  Function.update result.1 k (result.1 k - result.2)

theorem stageIIInner_above
    (alpha : ℕ → ℂ) (k count : ℕ) (x : ℕ → ℂ) (xlast : ℂ)
    (m : ℕ) (hm : k + count < m) :
    (stageIIInner alpha k count x xlast).1 m = x m := by
  induction count generalizing x xlast with
  | zero => simp [stageIIInner]
  | succ count ih =>
      simp only [stageIIInner]
      by_cases heq : alpha (k + count + 1) = alpha (k + count + 1 - k - 1)
      · rw [ite_eq_left heq]
        rw [ih _ _ (by omega)]
        simp [show m ≠ k + count + 1 by omega]
      · rw [ite_eq_right heq]
        rw [ih _ _ (by omega)]
        simp [show m ≠ k + count + 1 by omega]

theorem stageIISweep_above
    (alpha : ℕ → ℂ) (k count : ℕ) (x : ℕ → ℂ) (xlast : ℂ)
    (m : ℕ) (hm : k + count < m) :
    stageIISweep alpha k count x xlast m = x m := by
  simp [stageIISweep, show m ≠ k by omega,
    stageIIInner_above alpha k count x xlast m hm]

noncomputable def stageIIPrefixDot
    (k count : ℕ) (x c : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + count + 1), x j * c j

noncomputable def stageIIPrefixForwardDot
    (alpha : ℕ → ℂ) (k count : ℕ) (x c : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + count + 1),
    x j * stageIStep alpha c k j

theorem stageIIPrefixDot_succ
    (k count : ℕ) (x c : ℕ → ℂ) :
    stageIIPrefixDot k (count + 1) x c =
      stageIIPrefixDot k count x c + x (k + count + 1) * c (k + count + 1) := by
  unfold stageIIPrefixDot
  rw [show k + (count + 1) + 1 = (k + count + 1) + 1 by omega,
    Finset.sum_range_succ]

theorem stageIIPrefixForwardDot_succ
    (alpha : ℕ → ℂ) (k count : ℕ) (x c : ℕ → ℂ) :
    stageIIPrefixForwardDot alpha k (count + 1) x c =
      stageIIPrefixForwardDot alpha k count x c +
        x (k + count + 1) *
          stageIStep alpha c k (k + count + 1) := by
  unfold stageIIPrefixForwardDot
  rw [show k + (count + 1) + 1 = (k + count + 1) + 1 by omega,
    Finset.sum_range_succ]

theorem stageIIPrefixForwardDot_update_top
    (alpha : ℕ → ℂ) (k count : ℕ) (x c : ℕ → ℂ) (z : ℂ) :
    stageIIPrefixForwardDot alpha k count
        (Function.update x (k + count + 1) z) c =
      stageIIPrefixForwardDot alpha k count x c := by
  unfold stageIIPrefixForwardDot
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < k + count + 1 := Finset.mem_range.mp hj
  simp [show j ≠ k + count + 1 by omega]

theorem stageII_adjoint_invariant
    (alpha : ℕ → ℂ) (k count : ℕ) (x c : ℕ → ℂ) (xlast : ℂ) :
    stageIIPrefixDot k count
        (stageIISweep alpha k count x xlast) c =
      stageIIPrefixForwardDot alpha k count x c -
        xlast * c (StageILastSaved alpha k (k + count)) := by
  induction count generalizing x xlast with
  | zero =>
      have hupdate :
          (∑ j ∈ Finset.range k,
              Function.update x k (x k - xlast) j * c j) =
            ∑ j ∈ Finset.range k, x j * c j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        simp [show j ≠ k by omega]
      have hforward :
          (∑ j ∈ Finset.range k,
              x j * stageIStep alpha c k j) =
            ∑ j ∈ Finset.range k, x j * c j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        simp [stageIStep, Nat.le_of_lt hjk]
      rw [show StageILastSaved alpha k (k + 0) = k by
        exact StageILastSaved_eq_k_of_le alpha k k le_rfl]
      simp only [stageIIPrefixDot, stageIIPrefixForwardDot,
        stageIISweep, stageIIInner,
        Finset.sum_range_succ, Nat.add_zero]
      rw [hupdate, hforward]
      simp [stageIStep]
      ring
  | succ count ih =>
      let j := k + count + 1
      by_cases heq : alpha j = alpha (j - k - 1)
      · let x' := Function.update x j (x j / (k + 1 : ℂ))
        have hsweep :
            stageIISweep alpha k (count + 1) x xlast =
              stageIISweep alpha k count x' xlast := by
          funext m
          simp [stageIISweep, stageIIInner,
            j, heq, x']
        have htop : stageIISweep alpha k count x' xlast j = x' j :=
          stageIISweep_above alpha k count x' xlast j (by simp [j])
        have hprefix :
            stageIIPrefixForwardDot alpha k count x' c =
              stageIIPrefixForwardDot alpha k count x c := by
          simpa [j, x'] using
            stageIIPrefixForwardDot_update_top alpha k count x c
              (x j / (k + 1 : ℂ))
        have hstep :
            stageIStep alpha c k j =
              c j / (k + 1 : ℂ) :=
          stageIStep_of_equal alpha c (by simp [j]) heq
        have hlast :
            StageILastSaved alpha k (k + (count + 1)) =
              StageILastSaved alpha k (k + count) := by
          rw [show k + (count + 1) = (k + count) + 1 by omega]
          simp [StageILastSaved, heq, j]
        calc
          stageIIPrefixDot k (count + 1)
              (stageIISweep alpha k (count + 1) x xlast) c =
              stageIIPrefixDot k count
                  (stageIISweep alpha k count x' xlast) c +
                stageIISweep alpha k count x' xlast j * c j := by
            rw [hsweep, stageIIPrefixDot_succ]
          _ = (stageIIPrefixForwardDot alpha k count x' c -
                xlast * c (StageILastSaved alpha k (k + count))) +
              x' j * c j := by rw [ih x' xlast, htop]
          _ = stageIIPrefixForwardDot alpha k (count + 1) x c -
                xlast * c (StageILastSaved alpha k (k + (count + 1))) := by
            rw [stageIIPrefixForwardDot_succ, hprefix, hstep, hlast]
            simp [x']
            ring
      · let den := alpha j - alpha (j - k - 1)
        let temp := x j / den
        let x' := Function.update x j (temp - xlast)
        have hsweep :
            stageIISweep alpha k (count + 1) x xlast =
              stageIISweep alpha k count x' temp := by
          funext m
          simp [stageIISweep, stageIIInner,
            j, heq, den, temp, x']
        have htop : stageIISweep alpha k count x' temp j = x' j :=
          stageIISweep_above alpha k count x' temp j (by simp [j])
        have hprefix :
            stageIIPrefixForwardDot alpha k count x' c =
              stageIIPrefixForwardDot alpha k count x c := by
          simpa [j, x'] using
            stageIIPrefixForwardDot_update_top alpha k count x c
              (temp - xlast)
        have hstep :
            stageIStep alpha c k j =
              (c j - c (StageILastSaved alpha k (k + count))) / den := by
          have hs := stageIStep_of_distinct
            alpha c (k := k) (j := j) (by simp [j]) heq
          simpa [j, den] using hs
        have hlast :
            StageILastSaved alpha k (k + (count + 1)) = j := by
          rw [show k + (count + 1) = (k + count) + 1 by omega]
          simp [StageILastSaved, heq, j]
        calc
          stageIIPrefixDot k (count + 1)
              (stageIISweep alpha k (count + 1) x xlast) c =
              stageIIPrefixDot k count
                  (stageIISweep alpha k count x' temp) c +
                stageIISweep alpha k count x' temp j * c j := by
            rw [hsweep, stageIIPrefixDot_succ]
          _ = (stageIIPrefixForwardDot alpha k count x' c -
                temp * c (StageILastSaved alpha k (k + count))) +
              x' j * c j := by rw [ih x' temp, htop]
          _ = stageIIPrefixForwardDot alpha k (count + 1) x c -
                xlast * c (StageILastSaved alpha k (k + (count + 1))) := by
            rw [stageIIPrefixForwardDot_succ, hprefix, hstep, hlast]
            simp [x', temp, den]
            ring

theorem stageIIPrefixDot_full
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : ℕ → ℂ)
    (c : Fin (n + 1) → ℂ) :
    stageIIPrefixDot k (n - k) x (finExtend c) =
      (fun i : Fin (n + 1) => x i) ⬝ᵥ c := by
  unfold stageIIPrefixDot dotProduct
  rw [show k + (n - k) + 1 = n + 1 by omega]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => x j * finExtend c j) (n + 1)]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [FinExtend_apply]

theorem stageIIPrefixForwardDot_full
    {n : ℕ} (alpha : Fin (n + 1) → ℂ) (k : ℕ) (hk : k ≤ n)
    (x : ℕ → ℂ) (c : Fin (n + 1) → ℂ) :
    stageIIPrefixForwardDot (finExtend alpha) k (n - k)
        x (finExtend c) =
      (fun i : Fin (n + 1) => x i) ⬝ᵥ
        (StageILowerFactor alpha k).mulVec c := by
  rw [stageILowerFactor_mulVec]
  unfold stageIIPrefixForwardDot dotProduct
  rw [show k + (n - k) + 1 = n + 1 by omega]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => x j * stageIStep
      (finExtend alpha) (finExtend c) k j) (n + 1)]

theorem stageIISweep_dot
    {n : ℕ} (alpha : Fin (n + 1) → ℂ) (k : ℕ) (hk : k ≤ n)
    (x : ℕ → ℂ) (c : Fin (n + 1) → ℂ) :
    (fun i : Fin (n + 1) =>
        stageIISweep (finExtend alpha) k (n - k) x 0 i) ⬝ᵥ c =
      (fun i : Fin (n + 1) => x i) ⬝ᵥ
        (StageILowerFactor alpha k).mulVec c := by
  have h := stageII_adjoint_invariant
    (finExtend alpha) k (n - k) x (finExtend c) 0
  rw [stageIIPrefixDot_full k hk _ c,
    stageIIPrefixForwardDot_full alpha k hk x c] at h
  simpa using h

theorem stageIISweep_eq_lower_transpose_mulVec
    {n : ℕ} (alpha : Fin (n + 1) → ℂ) (k : ℕ) (hk : k ≤ n)
    (x : ℕ → ℂ) :
    (fun i : Fin (n + 1) =>
        stageIISweep (finExtend alpha) k (n - k) x 0 i) =
      (StageILowerFactor alpha k).transpose.mulVec
        (fun i : Fin (n + 1) => x i) := by
  funext i
  have hdot := stageIISweep_dot alpha k hk x (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot
  simpa [dotProduct, Pi.single_apply, eq_comm] using hdot

theorem stageIIOuter_restrict_eq_lowerProduct_transpose_mulVec
    {n : ℕ} (alpha : Fin (n + 1) → ℂ) (steps : ℕ) (hsteps : steps ≤ n)
    (x : ℕ → ℂ) :
    (fun i : Fin (n + 1) =>
        stageIIOuter
          (finExtend alpha) n steps x i) =
      (StageILowerProduct alpha steps).transpose.mulVec
        (fun i : Fin (n + 1) => x i) := by
  induction steps generalizing x with
  | zero =>
      simp [stageIIOuter, StageILowerProduct]
  | succ k ih =>
      let y := stageIISweep (finExtend alpha) k (n - k) x 0
      change (fun i : Fin (n + 1) =>
          stageIIOuter
            (finExtend alpha) n k y i) = _
      rw [ih (by omega) y]
      rw [stageIISweep_eq_lower_transpose_mulVec alpha k (by omega) x]
      rw [StageILowerProduct, Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec]

theorem stageII_restrict_eq_lowerProduct_transpose_mulVec
    {n : ℕ} (alpha : Fin (n + 1) → ℂ) (x : ℕ → ℂ) :
    (fun i : Fin (n + 1) =>
        vandermondeStageII (finExtend alpha) n x i) =
      (StageILowerProduct alpha n).transpose.mulVec
        (fun i : Fin (n + 1) => x i) := by
  unfold vandermondeStageII
  exact stageIIOuter_restrict_eq_lowerProduct_transpose_mulVec
    alpha n le_rfl x

theorem eq_factorized
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha b : Fin (n + 1) → ℂ) :
    orthogonalBasisCoefficientSolve theta beta gamma alpha b =
      vandermondeFactorized theta beta gamma alpha b := by
  change (fun i : Fin (n + 1) =>
      vandermondeStageII (finExtend alpha) n
        (vandermondeStageI theta beta gamma
          (finExtend alpha) n (finExtend b)) i) = _
  rw [stageII_restrict_eq_lowerProduct_transpose_mulVec]
  rw [stageI_restrict_eq_upperProduct_transpose_mulVec]
  rw [vandermondeFactorized, factorProduct,
    Matrix.transpose_mul, ← Matrix.mulVec_mulVec]

theorem hermite_solve
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha)
    (b : Fin (n + 1) → ℂ) :
    (HermiteConfluentVandermondeLike
        (fun i : Fin (n + 1) => p i) alpha).mulVec
        (orthogonalBasisCoefficientSolve theta beta gamma alpha b) = b := by
  rw [eq_factorized]
  exact hermite_Factorized_solve
    hp htheta alpha hcontig b

/-! ### Actual rounded operation graph for -/

/-- Scalar standard-model interface used by the rounded graph.
Each primitive returns an actual value and a local relative-error witness; no
factor perturbation or final error conclusion is stored in the interface. -/
structure ScalarRoundModel where
  u : ℝ
  u_nonneg : 0 ≤ u
  flAdd : ℂ → ℂ → ℂ
  flSub : ℂ → ℂ → ℂ
  flMul : ℂ → ℂ → ℂ
  flDiv : ℂ → ℂ → ℂ
  add_model : ∀ x y, ∃ δ : ℂ, ‖δ‖ ≤ u ∧ flAdd x y = (x + y) * (1 + δ)
  sub_model : ∀ x y, ∃ δ : ℂ, ‖δ‖ ≤ u ∧ flSub x y = (x - y) * (1 + δ)
  mul_model : ∀ x y, ∃ δ : ℂ, ‖δ‖ ≤ u ∧ flMul x y = (x * y) * (1 + δ)
  div_model : ∀ x y, ∃ δ : ℂ, ‖δ‖ ≤ u ∧ flDiv x y = (x / y) * (1 + δ)

/-- The strengthened standard model used in the printed proof of the relation.
Besides the usual multiplicative relative-error equation, subtraction admits
the equivalent reciprocal form. This is essential when a rounded node
difference is subsequently used as a divisor: it contributes a bounded
`(1+δ)` factor, exactly. -/
structure SourceRoundModel extends ScalarRoundModel where
  sub_model_div : ∀ x y, ∃ δ : ℂ, ‖δ‖ ≤ u ∧
    flSub x y = (x - y) / (1 + δ)
  /-- Negation is exact in the source floating-point model. -/
  flSub_zero_left : ∀ x, flSub 0 x = -x
  /-- Adding an exact zero to a stored floating-point value is exact. -/
  flAdd_zero_right : ∀ x, flAdd x 0 = x
  /-- Division of a stored floating-point value by the exact unit is exact. -/
  flDiv_one : ∀ x, flDiv x 1 = x

namespace ScalarRoundModel

/-- Exact arithmetic is the zero-unit-roundoff instance of the primitive
interface. -/
noncomputable def exact : ScalarRoundModel where
  u := 0
  u_nonneg := le_rfl
  flAdd := (· + ·)
  flSub := (· - ·)
  flMul := (· * ·)
  flDiv := (· / ·)
  add_model x y := ⟨0, by simp, by simp⟩
  sub_model x y := ⟨0, by simp, by simp⟩
  mul_model x y := ⟨0, by simp, by simp⟩
  div_model x y := ⟨0, by simp, by simp⟩

end ScalarRoundModel

namespace SourceRoundModel

/-- Exact arithmetic satisfies both equivalent forms of the source's standard
relative-error model. -/
noncomputable def exact : SourceRoundModel where
  toScalarRoundModel := ScalarRoundModel.exact
  sub_model_div x y := ⟨0, by simp [ScalarRoundModel.exact],
    by simp [ScalarRoundModel.exact]⟩
  flSub_zero_left x := by simp [ScalarRoundModel.exact]
  flAdd_zero_right x := by simp [ScalarRoundModel.exact]
  flDiv_one x := by simp [ScalarRoundModel.exact]

end SourceRoundModel

/-- One actual rounded Stage-I sweep.  The branch and `clast` graph is
identical to; subtraction and division are explicit primitive
rounding calls. -/
noncomputable def RoundedStageIStep
    (rm : ScalarRoundModel) (alpha c : ℕ → ℂ) (k : ℕ) : ℕ → ℂ :=
  fun j ↦
    if j ≤ k then c j
    else if alpha j = alpha (j - k - 1) then
      rm.flDiv (c j) (k + 1 : ℂ)
    else
      rm.flDiv
        (rm.flSub (c j) (c (StageILastSaved alpha k (j - 1))))
        (rm.flSub (alpha j) (alpha (j - k - 1)))

/-- The actual recursively rounded Stage-I states. -/
noncomputable def RoundedStageI
    (rm : ScalarRoundModel) (alpha f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => f
  | k + 1 => RoundedStageIStep rm alpha
      (RoundedStageI rm alpha f k) k

/-- Finite rounded Stage I used by the end-to-end executor. -/
noncomputable def RoundedStageIFin {N : ℕ}
    (rm : ScalarRoundModel) (alpha f : Fin N → ℂ) :
    ℕ → (Fin N → ℂ)
  | 0 => f
  | k + 1 => fun i ↦
      RoundedStageIStep rm
        (finExtend alpha)
        (finExtend
          (RoundedStageIFin rm alpha f k)) k i

/-- A rounded three-term inner product with the source evaluation order. -/
def RoundedThreeTerm
    (rm : ScalarRoundModel)
    (x0 w1 x1 w2 x2 : ℂ) : ℂ :=
  rm.flAdd (rm.flAdd x0 (rm.flMul w1 x1)) (rm.flMul w2 x2)

/-- One actual rounded Stage-II `U_k` sweep.  Coefficient differences and
ratios are formed by the same primitive graph that is charged in the relation. -/
noncomputable def RoundedStageIIStep
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) (alpha : ℕ → ℂ) (n k : ℕ)
    (a : ℕ → ℂ) : ℕ → ℂ :=
  fun i ↦
    if i = k then
      RoundedThreeTerm rm (a k)
        (rm.flSub (beta 0) (alpha k)) (a (k + 1))
        (rm.flDiv (gamma 1) (theta 1)) (a (k + 2))
    else if k < i ∧ i + 2 ≤ n then
      let j := i - k
      RoundedThreeTerm rm
        (rm.flDiv (a i) (theta (j - 1)))
        (rm.flSub (beta j) (alpha k)) (a (i + 1))
        (rm.flDiv (gamma (j + 1)) (theta (j + 1))) (a (i + 2))
    else if i = n - 1 then
      rm.flAdd
        (rm.flDiv (a (n - 1)) (theta (n - k - 2)))
        (rm.flMul (rm.flSub (beta (n - k - 1)) (alpha k)) (a n))
    else if i = n then
      rm.flDiv (a n) (theta (n - k - 1))
    else
      a i

/-- Actual rounded Stage II, applying `U_{n-1},...,U_0` in source order. -/
noncomputable def RoundedStageIIFin
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ} (alpha : Fin (n + 1) → ℂ) :
    ℕ → (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ)
  | 0, a => a
  | k + 1, a => RoundedStageIIFin rm
      theta beta gamma alpha k
      (fun i ↦ RoundedStageIIStep rm theta beta gamma
        (finExtend alpha) n k (finExtend a) i)

/-- End-to-end actual rounded. -/
noncomputable def VandermondeFactorizationRounded
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  let c := RoundedStageIFin rm alpha f n
  RoundedStageIIFin rm theta beta gamma alpha n c

theorem RoundedStageIStep_exact
    (alpha c : ℕ → ℂ) (k : ℕ) :
    RoundedStageIStep
        ScalarRoundModel.exact alpha c k =
      stageIStep alpha c k := by
  funext j
  simp [RoundedStageIStep,
    ScalarRoundModel.exact, stageIStep]

theorem RoundedStageIFin_exact {N : ℕ}
    (alpha f : Fin N → ℂ) (steps : ℕ) :
    RoundedStageIFin
        ScalarRoundModel.exact alpha f steps =
      stageIFin alpha f steps := by
  induction steps with
  | zero => rfl
  | succ k ih =>
      funext i
      simp only [RoundedStageIFin,
        stageIFin]
      rw [ih, RoundedStageIStep_exact]
      rfl

theorem RoundedStageIIStep_exact
    (theta beta gamma alpha : ℕ → ℂ) (n k : ℕ) (a : ℕ → ℂ) :
    RoundedStageIIStep
        ScalarRoundModel.exact theta beta gamma alpha n k a =
      printedStageIIStep theta beta gamma alpha n k a := by
  funext i
  simp only [RoundedStageIIStep,
    printedStageIIStep]
  split_ifs <;> simp [RoundedThreeTerm,
    ScalarRoundModel.exact]

theorem RoundedStageIIFin_exact
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (steps : ℕ) (a : Fin (n + 1) → ℂ) :
    RoundedStageIIFin
        ScalarRoundModel.exact theta beta gamma alpha steps a =
      stageIIFin theta beta gamma alpha steps a := by
  induction steps generalizing a with
  | zero => rfl
  | succ k ih =>
      simp only [RoundedStageIIFin,
        stageIIFin]
      rw [RoundedStageIIStep_exact, ih]
      rfl

/-- Exact arithmetic specialization of the actual rounded graph recovers the
exact finite executor. -/
theorem Rounded_exact
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    VandermondeFactorizationRounded ScalarRoundModel.exact
        theta beta gamma alpha f =
      vandermondeFactorizationPrinted theta beta gamma alpha f := by
  simp only [VandermondeFactorizationRounded, vandermondeFactorizationPrinted]
  rw [RoundedStageIFin_exact,
    RoundedStageIIFin_exact]

namespace ScalarRoundModel

noncomputable def addError (rm : ScalarRoundModel) (x y : ℂ) : ℂ :=
  if x + y = 0 then 0 else Classical.choose (rm.add_model x y)

theorem addError_bound (rm : ScalarRoundModel) (x y : ℂ) :
    ‖rm.addError x y‖ ≤ rm.u :=
  by
    by_cases h : x + y = 0
    · simp [addError, h, rm.u_nonneg]
    · simpa [addError, h] using (Classical.choose_spec (rm.add_model x y)).1

theorem flAdd_eq (rm : ScalarRoundModel) (x y : ℂ) :
    rm.flAdd x y = (x + y) * (1 + rm.addError x y) :=
  by
    by_cases h : x + y = 0
    · have hs := (Classical.choose_spec (rm.add_model x y)).2
      have hz : rm.flAdd x y = 0 :=
        hs.trans (mul_eq_zero.mpr (Or.inl h))
      simp [addError, h, hz]
    · simpa [addError, h] using (Classical.choose_spec (rm.add_model x y)).2

noncomputable def subError (rm : ScalarRoundModel) (x y : ℂ) : ℂ :=
  if x - y = 0 then 0 else Classical.choose (rm.sub_model x y)

theorem subError_bound (rm : ScalarRoundModel) (x y : ℂ) :
    ‖rm.subError x y‖ ≤ rm.u :=
  by
    by_cases h : x - y = 0
    · simp [subError, h, rm.u_nonneg]
    · simpa [subError, h] using (Classical.choose_spec (rm.sub_model x y)).1

theorem flSub_eq (rm : ScalarRoundModel) (x y : ℂ) :
    rm.flSub x y = (x - y) * (1 + rm.subError x y) :=
  by
    by_cases h : x - y = 0
    · have hs := (Classical.choose_spec (rm.sub_model x y)).2
      have hz : rm.flSub x y = 0 :=
        hs.trans (mul_eq_zero.mpr (Or.inl h))
      simp [subError, h, hz]
    · simpa [subError, h] using (Classical.choose_spec (rm.sub_model x y)).2

noncomputable def mulError (rm : ScalarRoundModel) (x y : ℂ) : ℂ :=
  if x * y = 0 then 0 else Classical.choose (rm.mul_model x y)

theorem mulError_bound (rm : ScalarRoundModel) (x y : ℂ) :
    ‖rm.mulError x y‖ ≤ rm.u :=
  by
    by_cases h : x * y = 0
    · simp [mulError, h, rm.u_nonneg]
    · simpa [mulError, h] using (Classical.choose_spec (rm.mul_model x y)).1

theorem flMul_eq (rm : ScalarRoundModel) (x y : ℂ) :
    rm.flMul x y = (x * y) * (1 + rm.mulError x y) :=
  by
    by_cases h : x * y = 0
    · have hs := (Classical.choose_spec (rm.mul_model x y)).2
      have hz : rm.flMul x y = 0 :=
        hs.trans (mul_eq_zero.mpr (Or.inl h))
      simp [mulError, h, hz]
    · simpa [mulError, h] using (Classical.choose_spec (rm.mul_model x y)).2

noncomputable def divError (rm : ScalarRoundModel) (x y : ℂ) : ℂ :=
  if x / y = 0 then 0 else Classical.choose (rm.div_model x y)

theorem divError_bound (rm : ScalarRoundModel) (x y : ℂ) :
    ‖rm.divError x y‖ ≤ rm.u :=
  by
    by_cases h : x / y = 0
    · simp [divError, h, rm.u_nonneg]
    · simpa [divError, h] using (Classical.choose_spec (rm.div_model x y)).1

theorem flDiv_eq (rm : ScalarRoundModel) (x y : ℂ) :
    rm.flDiv x y = (x / y) * (1 + rm.divError x y) :=
  by
    by_cases h : x / y = 0
    · have hs := (Classical.choose_spec (rm.div_model x y)).2
      have hz : rm.flDiv x y = 0 :=
        hs.trans (mul_eq_zero.mpr (Or.inl h))
      simp [divError, h, hz]
    · simpa [divError, h] using (Classical.choose_spec (rm.div_model x y)).2

end ScalarRoundModel

namespace SourceRoundModel

noncomputable def subDivError (rm : SourceRoundModel) (x y : ℂ) : ℂ :=
  Classical.choose (rm.sub_model_div x y)

theorem subDivError_bound (rm : SourceRoundModel) (x y : ℂ) :
    ‖rm.subDivError x y‖ ≤ rm.u :=
  (Classical.choose_spec (rm.sub_model_div x y)).1

theorem flSub_eq_div (rm : SourceRoundModel) (x y : ℂ) :
    rm.flSub x y = (x - y) / (1 + rm.subDivError x y) :=
  (Classical.choose_spec (rm.sub_model_div x y)).2

end SourceRoundModel

noncomputable def ComplexErrorProd :
    (m : ℕ) → (Fin m → ℂ) → ℂ
  | 0, _ => 1
  | m + 1, δ => (1 + δ 0) * ComplexErrorProd m (fun i => δ i.succ)

theorem ComplexErrorProd_norm_le
    (u : ℝ) (hu : 0 ≤ u) : ∀ (m : ℕ) (δ : Fin m → ℂ),
    (∀ i, ‖δ i‖ ≤ u) →
      ‖ComplexErrorProd m δ‖ ≤ (1 + u) ^ m := by
  intro m
  induction m with
  | zero =>
      intro δ hδ
      simp [ComplexErrorProd]
  | succ m ih =>
      intro δ hδ
      rw [ComplexErrorProd, norm_mul]
      calc
        ‖1 + δ 0‖ * ‖ComplexErrorProd m (fun i => δ i.succ)‖
            ≤ (1 + ‖δ 0‖) * ‖ComplexErrorProd m (fun i => δ i.succ)‖ := by
              simpa using mul_le_mul_of_nonneg_right
                (norm_add_le 1 (δ 0)) (norm_nonneg _)
        _ ≤ (1 + u) * (1 + u) ^ m := by
              apply mul_le_mul
              · linarith [hδ 0]
              · exact ih (fun i => δ i.succ) (fun i => hδ i.succ)
              · exact norm_nonneg _
              · linarith
        _ = (1 + u) ^ (m + 1) := by rw [pow_succ]; ring

theorem ComplexErrorProd_sub_one_norm_le
    (u : ℝ) (hu : 0 ≤ u) : ∀ (m : ℕ) (δ : Fin m → ℂ),
    (∀ i, ‖δ i‖ ≤ u) →
      ‖ComplexErrorProd m δ - 1‖ ≤ (1 + u) ^ m - 1 := by
  intro m
  induction m with
  | zero =>
      intro δ hδ
      simp [ComplexErrorProd]
  | succ m ih =>
      intro δ hδ
      let tail := ComplexErrorProd m (fun i => δ i.succ)
      have hrewrite : (1 + δ 0) * tail - 1 = δ 0 * tail + (tail - 1) := by ring
      rw [ComplexErrorProd, hrewrite]
      calc
        ‖δ 0 * tail + (tail - 1)‖ ≤ ‖δ 0 * tail‖ + ‖tail - 1‖ := norm_add_le _ _
        _ = ‖δ 0‖ * ‖tail‖ + ‖tail - 1‖ := by rw [norm_mul]
        _ ≤ u * (1 + u) ^ m + ((1 + u) ^ m - 1) := by
              apply add_le_add
              · exact mul_le_mul (hδ 0)
                  (ComplexErrorProd_norm_le u hu m _ (fun i => hδ i.succ))
                  (norm_nonneg _) hu
              · exact ih (fun i => δ i.succ) (fun i => hδ i.succ)
        _ = (1 + u) ^ (m + 1) - 1 := by rw [pow_succ]; ring

theorem one_add_ne_zero_of_norm_lt_one {δ : ℂ}
    (hδ : ‖δ‖ < 1) : 1 + δ ≠ 0 := by
  intro hzero
  have hδeq : δ = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_comm] using hzero
  rw [hδeq] at hδ
  norm_num at hδ

/-! ### Operational division nonbreakdown for rounded -/

/-- A nonzero exact difference remains nonzero after the actual rounded
subtraction primitive.  This is the key operational fact needed before that
rounded difference is passed to `flDiv` in the distinct-node branch. -/
theorem flSub_ne_zero_of_ne
    (rm : ScalarRoundModel) (huround : rm.u < 1)
    {x y : ℂ} (hxy : x ≠ y) :
    rm.flSub x y ≠ 0 := by
  rw [ScalarRoundModel.flSub_eq]
  exact mul_ne_zero (sub_ne_zero.mpr hxy)
    (one_add_ne_zero_of_norm_lt_one
      ((rm.subError_bound x y).trans_lt huround))

/-- The denominator selected by one active Stage-I row of the literal rounded
executor.  Equal nodes use the exact positive integer `k+1`; distinct nodes
use the actually rounded node difference. -/
noncomputable def RoundedStageIDenominator
    (rm : ScalarRoundModel) (alpha : ℕ → ℂ) (k j : ℕ) : ℂ :=
  if alpha j = alpha (j - k - 1) then
    (k + 1 : ℂ)
  else
    rm.flSub (alpha j) (alpha (j - k - 1))

/-- Every Stage-I denominator selected by the actual rounded branch graph is
nonzero when `u < 1`. -/
theorem RoundedStageIDenominator_ne_zero
    (rm : ScalarRoundModel) (huround : rm.u < 1)
    (alpha : ℕ → ℂ) (k j : ℕ) :
    RoundedStageIDenominator rm alpha k j ≠ 0 := by
  by_cases heq : alpha j = alpha (j - k - 1)
  · simp only [RoundedStageIDenominator, heq, if_true]
    exact_mod_cast Nat.succ_ne_zero k
  · simp only [RoundedStageIDenominator, heq, if_false]
    exact flSub_ne_zero_of_ne rm huround heq

/-- Complete inventory of the exact recurrence-coefficient denominators that
can be supplied to `flDiv` by one Stage-II sweep.  The two `interior` fields
correspond to `theta (j-1)` and `theta (j+1)` with `j=i-k`; the last two fields
are the printed terminal-row denominators. -/
structure RoundedStageIIDivisorsNonzero
    (theta : ℕ → ℂ) (n k : ℕ) : Prop where
  thetaOne : theta 1 ≠ 0
  thetaInteriorLeft : ∀ i, theta (i - k - 1) ≠ 0
  thetaInteriorRight : ∀ i, theta (i - k + 1) ≠ 0
  thetaTerminalPrev : theta (n - k - 2) ≠ 0
  thetaTerminalLast : theta (n - k - 1) ≠ 0

/-- A nowhere-zero recurrence coefficient sequence discharges the complete
Stage-II divisor inventory. -/
theorem RoundedStageIIDivisorsNonzero_of_theta
    {theta : ℕ → ℂ} (htheta : ∀ j, theta j ≠ 0) (n k : ℕ) :
    RoundedStageIIDivisorsNonzero theta n k where
  thetaOne := htheta 1
  thetaInteriorLeft i := htheta (i - k - 1)
  thetaInteriorRight i := htheta (i - k + 1)
  thetaTerminalPrev := htheta (n - k - 2)
  thetaTerminalLast := htheta (n - k - 1)

/-- End-to-end nonbreakdown certificate for every division reached by the
finite rounded executor. -/
def RoundedDivisionsNonzero
    (rm : ScalarRoundModel) (theta : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) : Prop :=
  (∀ k, k < n → ∀ i : Fin (n + 1),
      RoundedStageIDenominator rm
        (finExtend alpha) k i ≠ 0) ∧
    (∀ k, k < n → RoundedStageIIDivisorsNonzero theta n k)

/-- The source smallness condition and the printed `theta_j ≠ 0` assumption
derive operational nonbreakdown; it is not assumed as an opaque executor
precondition. -/
theorem Rounded_divisions_nonzero
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta : ℕ → ℂ) (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) :
    RoundedDivisionsNonzero
      rm.toScalarRoundModel theta alpha := by
  constructor
  · intro k _hk i
    exact RoundedStageIDenominator_ne_zero
      rm.toScalarRoundModel huround (finExtend alpha) k i
  · intro k _hk
    exact RoundedStageIIDivisorsNonzero_of_theta htheta n k

noncomputable def StageIRowMultiplier {N : ℕ}
    (rm : SourceRoundModel) (alpha c : Fin N → ℂ) (k : ℕ)
    (i : Fin N) : ℂ :=
  let base := rm.toScalarRoundModel
  let a := finExtend alpha
  let x := finExtend c
  let saved := StageILastSaved a k ((i : ℕ) - 1)
  if (i : ℕ) ≤ k then 1
  else if a i = a ((i : ℕ) - k - 1) then
    1 + base.divError (x i) (k + 1 : ℂ)
  else
    (1 + base.subError (x i) (x saved)) *
      (1 + rm.subDivError (a i) (a ((i : ℕ) - k - 1))) *
      (1 + base.divError
        (base.flSub (x i) (x saved))
        (base.flSub (a i) (a ((i : ℕ) - k - 1))))

noncomputable def RoundedStageILowerFactor {N : ℕ}
    (rm : SourceRoundModel) (alpha c : Fin N → ℂ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => StageIRowMultiplier rm alpha c k i *
    StageILowerFactor alpha k i j

theorem roundedStageILowerFactor_mulVec {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha c : Fin N → ℂ) (k : ℕ) :
    (RoundedStageILowerFactor rm alpha c k).mulVec c =
      fun i : Fin N => RoundedStageIStep
        rm.toScalarRoundModel (finExtend alpha)
          (finExtend c) k i := by
  funext i
  let base := rm.toScalarRoundModel
  let a := finExtend alpha
  let x := finExtend c
  let saved := StageILastSaved a k ((i : ℕ) - 1)
  have hrow :
      (RoundedStageILowerFactor rm alpha c k).mulVec c i =
        StageIRowMultiplier rm alpha c k i *
          (StageILowerFactor alpha k).mulVec c i := by
    simp only [RoundedStageILowerFactor, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [hrow, stageILowerFactor_mulVec]
  change StageIRowMultiplier rm alpha c k i *
      stageIStep a x k i =
    RoundedStageIStep base a x k i
  by_cases hik : (i : ℕ) ≤ k
  · simp [StageIRowMultiplier, stageIStep,
      RoundedStageIStep, hik]
  · by_cases heq : a i = a ((i : ℕ) - k - 1)
    · simp only [StageIRowMultiplier,
        stageIStep,
        RoundedStageIStep, hik, if_false, heq, if_true,
        base, a, x]
      rw [ScalarRoundModel.flDiv_eq]
      ring
    · have hden : a i - a ((i : ℕ) - k - 1) ≠ 0 := sub_ne_zero.mpr heq
      have hsubdiv :
          1 + rm.subDivError (a i) (a ((i : ℕ) - k - 1)) ≠ 0 := by
        apply one_add_ne_zero_of_norm_lt_one
        exact (rm.subDivError_bound _ _).trans_lt huround
      simp only [StageIRowMultiplier, hik, if_false, heq,
        stageIStep,
        RoundedStageIStep, base, a, x]
      rw [ScalarRoundModel.flDiv_eq,
        ScalarRoundModel.flSub_eq,
        SourceRoundModel.flSub_eq_div]
      field_simp [hden, hsubdiv]

theorem stageIRowMultiplier_sub_one_norm_le {N : ℕ}
    (rm : SourceRoundModel)
    (alpha c : Fin N → ℂ) (k : ℕ) (i : Fin N) :
    ‖StageIRowMultiplier rm alpha c k i - 1‖ ≤
      (1 + rm.u) ^ 3 - 1 := by
  let base := rm.toScalarRoundModel
  let a := finExtend alpha
  let x := finExtend c
  let saved := StageILastSaved a k ((i : ℕ) - 1)
  by_cases hik : (i : ℕ) ≤ k
  · have hbase : 1 ≤ 1 + rm.u := by linarith [rm.u_nonneg]
    have hp : 1 ≤ (1 + rm.u) ^ 3 := one_le_pow₀ hbase
    simpa [StageIRowMultiplier, hik] using (sub_nonneg.mpr hp)
  · by_cases heq : a i = a ((i : ℕ) - k - 1)
    · simp only [StageIRowMultiplier, hik, if_false, heq, if_true,
        a, add_sub_cancel_left]
      apply (base.divError_bound _ _).trans
      have hu := rm.u_nonneg
      nlinarith [sq_nonneg rm.u, mul_nonneg hu (sq_nonneg rm.u)]
    · let δ0 := base.subError (x i) (x saved)
      let δ1 := rm.subDivError (a i) (a ((i : ℕ) - k - 1))
      let δ2 := base.divError
        (base.flSub (x i) (x saved))
        (base.flSub (a i) (a ((i : ℕ) - k - 1)))
      have hδ : ∀ r : Fin 3, ‖![δ0, δ1, δ2] r‖ ≤ rm.u := by
        intro r
        fin_cases r
        · exact base.subError_bound _ _
        · exact rm.subDivError_bound _ _
        · exact base.divError_bound _ _
      have hprod := ComplexErrorProd_sub_one_norm_le
        rm.u rm.u_nonneg 3 ![δ0, δ1, δ2] hδ
      have heq' : alpha i ≠
          finExtend alpha ((i : ℕ) - k - 1) := by
        simpa [a] using heq
      simpa [StageIRowMultiplier, hik, heq, base, a, x, saved,
        heq', δ0, δ1, δ2, ComplexErrorProd, mul_assoc] using hprod

noncomputable def RoundedStageIDelta {N : ℕ}
    (rm : SourceRoundModel) (alpha c : Fin N → ℂ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  RoundedStageILowerFactor rm alpha c k -
    StageILowerFactor alpha k

/-- produced from the actual rounded Stage-I operation
graph.  The perturbation matrix is extracted from the primitive rounding
witnesses and is not supplied as an assumption. -/
theorem actual_stageI {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha c : Fin N → ℂ) (k : ℕ) :
    (StageILowerFactor alpha k +
        RoundedStageIDelta rm alpha c k).mulVec c =
      (fun i : Fin N => RoundedStageIStep
        rm.toScalarRoundModel (finExtend alpha)
          (finExtend c) k i) ∧
    ∀ i j,
      ‖RoundedStageIDelta rm alpha c k i j‖ ≤
        ((1 + rm.u) ^ 3 - 1) * ‖StageILowerFactor alpha k i j‖ := by
  constructor
  · rw [show StageILowerFactor alpha k +
        RoundedStageIDelta rm alpha c k =
      RoundedStageILowerFactor rm alpha c k by
        ext i j
        simp [RoundedStageIDelta]]
    exact roundedStageILowerFactor_mulVec rm huround alpha c k
  · intro i j
    change ‖StageIRowMultiplier rm alpha c k i *
        StageILowerFactor alpha k i j -
      StageILowerFactor alpha k i j‖ ≤ _
    rw [show StageIRowMultiplier rm alpha c k i *
          StageILowerFactor alpha k i j -
        StageILowerFactor alpha k i j =
          (StageIRowMultiplier rm alpha c k i - 1) *
            StageILowerFactor alpha k i j by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (stageIRowMultiplier_sub_one_norm_le rm alpha c k i)
      (norm_nonneg _)

noncomputable def ThreeTermMul1
    (rm : ScalarRoundModel) (w1 x1 : ℂ) : ℂ :=
  rm.flMul w1 x1

noncomputable def ThreeTermMul2
    (rm : ScalarRoundModel) (w2 x2 : ℂ) : ℂ :=
  rm.flMul w2 x2

noncomputable def ThreeTermSum1
    (rm : ScalarRoundModel) (x0 w1 x1 : ℂ) : ℂ :=
  rm.flAdd x0 (ThreeTermMul1 rm w1 x1)

noncomputable def ThreeTermEta0
    (rm : ScalarRoundModel) (x0 w1 x1 w2 x2 : ℂ) : ℂ :=
  (1 + rm.addError x0 (ThreeTermMul1 rm w1 x1)) *
    (1 + rm.addError
      (ThreeTermSum1 rm x0 w1 x1)
      (ThreeTermMul2 rm w2 x2))

noncomputable def ThreeTermEta1
    (rm : ScalarRoundModel) (x0 w1 x1 w2 x2 : ℂ) : ℂ :=
  (1 + rm.mulError w1 x1) *
    (1 + rm.addError x0 (ThreeTermMul1 rm w1 x1)) *
    (1 + rm.addError
      (ThreeTermSum1 rm x0 w1 x1)
      (ThreeTermMul2 rm w2 x2))

noncomputable def ThreeTermEta2
    (rm : ScalarRoundModel) (x0 w1 x1 w2 x2 : ℂ) : ℂ :=
  (1 + rm.mulError w2 x2) *
    (1 + rm.addError
      (ThreeTermSum1 rm x0 w1 x1)
      (ThreeTermMul2 rm w2 x2))

theorem RoundedThreeTerm_linearized
    (rm : ScalarRoundModel) (x0 w1 x1 w2 x2 : ℂ) :
    RoundedThreeTerm rm x0 w1 x1 w2 x2 =
      ThreeTermEta0 rm x0 w1 x1 w2 x2 * x0 +
      ThreeTermEta1 rm x0 w1 x1 w2 x2 * w1 * x1 +
      ThreeTermEta2 rm x0 w1 x1 w2 x2 * w2 * x2 := by
  rw [RoundedThreeTerm,
    ScalarRoundModel.flAdd_eq,
    ScalarRoundModel.flAdd_eq,
    ScalarRoundModel.flMul_eq,
    ScalarRoundModel.flMul_eq]
  simp only [ThreeTermEta0, ThreeTermEta1,
    ThreeTermEta2, ThreeTermMul1,
    ThreeTermMul2, ThreeTermSum1]
  rw [ScalarRoundModel.flMul_eq,
    ScalarRoundModel.flMul_eq,
    ScalarRoundModel.flAdd_eq]
  ring

theorem ThreeTermEta0_sub_one_norm_le
    (rm : ScalarRoundModel) (x0 w1 x1 w2 x2 : ℂ) :
    ‖ThreeTermEta0 rm x0 w1 x1 w2 x2 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ0 := rm.addError x0 (ThreeTermMul1 rm w1 x1)
  let δ1 := rm.addError
    (ThreeTermSum1 rm x0 w1 x1)
    (ThreeTermMul2 rm w2 x2)
  have hδ : ∀ r : Fin 4, ‖![δ0, δ1, 0, 0] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact rm.addError_bound _ _
    · exact rm.addError_bound _ _
    · simpa using rm.u_nonneg
    · simpa using rm.u_nonneg
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![δ0, δ1, 0, 0] hδ
  simpa [ThreeTermEta0, δ0, δ1,
    ComplexErrorProd, mul_assoc] using h

theorem ThreeTermEta1_sub_one_norm_le
    (rm : ScalarRoundModel) (x0 w1 x1 w2 x2 : ℂ) :
    ‖ThreeTermEta1 rm x0 w1 x1 w2 x2 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ0 := rm.mulError w1 x1
  let δ1 := rm.addError x0 (ThreeTermMul1 rm w1 x1)
  let δ2 := rm.addError
    (ThreeTermSum1 rm x0 w1 x1)
    (ThreeTermMul2 rm w2 x2)
  have hδ : ∀ r : Fin 4, ‖![δ0, δ1, δ2, 0] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact rm.mulError_bound _ _
    · exact rm.addError_bound _ _
    · exact rm.addError_bound _ _
    · simpa using rm.u_nonneg
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![δ0, δ1, δ2, 0] hδ
  simpa [ThreeTermEta1, δ0, δ1, δ2,
    ComplexErrorProd, mul_assoc] using h

theorem ThreeTermEta2_sub_one_norm_le
    (rm : ScalarRoundModel) (x0 w1 x1 w2 x2 : ℂ) :
    ‖ThreeTermEta2 rm x0 w1 x1 w2 x2 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ0 := rm.mulError w2 x2
  let δ1 := rm.addError
    (ThreeTermSum1 rm x0 w1 x1)
    (ThreeTermMul2 rm w2 x2)
  have hδ : ∀ r : Fin 4, ‖![δ0, δ1, 0, 0] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact rm.mulError_bound _ _
    · exact rm.addError_bound _ _
    · simpa using rm.u_nonneg
    · simpa using rm.u_nonneg
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![δ0, δ1, 0, 0] hδ
  simpa [ThreeTermEta2, δ0, δ1,
    ComplexErrorProd, mul_assoc] using h

noncomputable def ThreeTermTotalEta0
    (rm : ScalarRoundModel) (ε0 x0 w1 x1 w2 x2 : ℂ) : ℂ :=
  (1 + ε0) * ThreeTermEta0 rm x0 w1 x1 w2 x2

noncomputable def ThreeTermTotalEta1
    (rm : ScalarRoundModel) (ε1 x0 w1 x1 w2 x2 : ℂ) : ℂ :=
  (1 + ε1) * ThreeTermEta1 rm x0 w1 x1 w2 x2

noncomputable def ThreeTermTotalEta2
    (rm : ScalarRoundModel) (ε2 x0 w1 x1 w2 x2 : ℂ) : ℂ :=
  (1 + ε2) * ThreeTermEta2 rm x0 w1 x1 w2 x2

theorem ThreeTermTotalEta0_sub_one_norm_le
    (rm : ScalarRoundModel) (ε0 x0 w1 x1 w2 x2 : ℂ)
    (hε0 : ‖ε0‖ ≤ rm.u) :
    ‖ThreeTermTotalEta0 rm ε0 x0 w1 x1 w2 x2 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ1 := rm.addError x0 (ThreeTermMul1 rm w1 x1)
  let δ2 := rm.addError
    (ThreeTermSum1 rm x0 w1 x1)
    (ThreeTermMul2 rm w2 x2)
  have hδ : ∀ r : Fin 4, ‖![ε0, δ1, δ2, 0] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact hε0
    · exact rm.addError_bound _ _
    · exact rm.addError_bound _ _
    · simpa using rm.u_nonneg
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![ε0, δ1, δ2, 0] hδ
  simpa [ThreeTermTotalEta0, ThreeTermEta0,
    δ1, δ2, ComplexErrorProd, mul_assoc] using h

theorem ThreeTermTotalEta1_sub_one_norm_le
    (rm : ScalarRoundModel) (ε1 x0 w1 x1 w2 x2 : ℂ)
    (hε1 : ‖ε1‖ ≤ rm.u) :
    ‖ThreeTermTotalEta1 rm ε1 x0 w1 x1 w2 x2 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ1 := rm.mulError w1 x1
  let δ2 := rm.addError x0 (ThreeTermMul1 rm w1 x1)
  let δ3 := rm.addError
    (ThreeTermSum1 rm x0 w1 x1)
    (ThreeTermMul2 rm w2 x2)
  have hδ : ∀ r : Fin 4, ‖![ε1, δ1, δ2, δ3] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact hε1
    · exact rm.mulError_bound _ _
    · exact rm.addError_bound _ _
    · exact rm.addError_bound _ _
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![ε1, δ1, δ2, δ3] hδ
  simpa [ThreeTermTotalEta1, ThreeTermEta1,
    δ1, δ2, δ3, ComplexErrorProd, mul_assoc] using h

theorem ThreeTermTotalEta2_sub_one_norm_le
    (rm : ScalarRoundModel) (ε2 x0 w1 x1 w2 x2 : ℂ)
    (hε2 : ‖ε2‖ ≤ rm.u) :
    ‖ThreeTermTotalEta2 rm ε2 x0 w1 x1 w2 x2 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ1 := rm.mulError w2 x2
  let δ2 := rm.addError
    (ThreeTermSum1 rm x0 w1 x1)
    (ThreeTermMul2 rm w2 x2)
  have hδ : ∀ r : Fin 4, ‖![ε2, δ1, δ2, 0] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact hε2
    · exact rm.mulError_bound _ _
    · exact rm.addError_bound _ _
    · simpa using rm.u_nonneg
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![ε2, δ1, δ2, 0] hδ
  simpa [ThreeTermTotalEta2, ThreeTermEta2,
    δ1, δ2, ComplexErrorProd, mul_assoc] using h

noncomputable def TwoTermTotalEta0
    (rm : ScalarRoundModel) (ε0 x0 w x1 : ℂ) : ℂ :=
  (1 + ε0) * (1 + rm.addError x0 (rm.flMul w x1))

noncomputable def TwoTermTotalEta1
    (rm : ScalarRoundModel) (ε1 x0 w x1 : ℂ) : ℂ :=
  (1 + ε1) * (1 + rm.mulError w x1) *
    (1 + rm.addError x0 (rm.flMul w x1))

theorem TwoTermTotalEta0_sub_one_norm_le
    (rm : ScalarRoundModel) (ε0 x0 w x1 : ℂ)
    (hε0 : ‖ε0‖ ≤ rm.u) :
    ‖TwoTermTotalEta0 rm ε0 x0 w x1 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ1 := rm.addError x0 (rm.flMul w x1)
  have hδ : ∀ r : Fin 4, ‖![ε0, δ1, 0, 0] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact hε0
    · exact rm.addError_bound _ _
    · simpa using rm.u_nonneg
    · simpa using rm.u_nonneg
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![ε0, δ1, 0, 0] hδ
  simpa [TwoTermTotalEta0, δ1,
    ComplexErrorProd, mul_assoc] using h

theorem TwoTermTotalEta1_sub_one_norm_le
    (rm : ScalarRoundModel) (ε1 x0 w x1 : ℂ)
    (hε1 : ‖ε1‖ ≤ rm.u) :
    ‖TwoTermTotalEta1 rm ε1 x0 w x1 - 1‖ ≤
      (1 + rm.u) ^ 4 - 1 := by
  let δ1 := rm.mulError w x1
  let δ2 := rm.addError x0 (rm.flMul w x1)
  have hδ : ∀ r : Fin 4, ‖![ε1, δ1, δ2, 0] r‖ ≤ rm.u := by
    intro r
    fin_cases r
    · exact hε1
    · exact rm.mulError_bound _ _
    · exact rm.addError_bound _ _
    · simpa using rm.u_nonneg
  have h := ComplexErrorProd_sub_one_norm_le
    rm.u rm.u_nonneg 4 ![ε1, δ1, δ2, 0] hδ
  simpa [TwoTermTotalEta1, δ1, δ2,
    ComplexErrorProd, mul_assoc] using h

theorem RoundedThreeTerm_precomputed_linearized
    (rm : ScalarRoundModel)
    (x0hat w1hat x1 w2hat x2 x0 w1 w2 ε0 ε1 ε2 : ℂ)
    (hx0 : x0hat = x0 * (1 + ε0))
    (hw1 : w1hat = w1 * (1 + ε1))
    (hw2 : w2hat = w2 * (1 + ε2)) :
    RoundedThreeTerm rm x0hat w1hat x1 w2hat x2 =
      ThreeTermTotalEta0 rm ε0 x0hat w1hat x1 w2hat x2 * x0 +
      ThreeTermTotalEta1 rm ε1 x0hat w1hat x1 w2hat x2 * w1 * x1 +
      ThreeTermTotalEta2 rm ε2 x0hat w1hat x1 w2hat x2 * w2 * x2 := by
  let η0 := ThreeTermEta0 rm x0hat w1hat x1 w2hat x2
  let η1 := ThreeTermEta1 rm x0hat w1hat x1 w2hat x2
  let η2 := ThreeTermEta2 rm x0hat w1hat x1 w2hat x2
  have hlin := RoundedThreeTerm_linearized rm x0hat w1hat x1 w2hat x2
  change RoundedThreeTerm rm x0hat w1hat x1 w2hat x2 =
    η0 * x0hat + η1 * w1hat * x1 + η2 * w2hat * x2 at hlin
  change RoundedThreeTerm rm x0hat w1hat x1 w2hat x2 =
    (1 + ε0) * η0 * x0 + (1 + ε1) * η1 * w1 * x1 +
      (1 + ε2) * η2 * w2 * x2
  rw [hlin, hx0, hw1, hw2]
  ring

theorem RoundedTwoTerm_precomputed_linearized
    (rm : ScalarRoundModel)
    (x0hat what x1 x0 w ε0 ε1 : ℂ)
    (hx0 : x0hat = x0 * (1 + ε0))
    (hw : what = w * (1 + ε1)) :
    rm.flAdd x0hat (rm.flMul what x1) =
      TwoTermTotalEta0 rm ε0 x0hat what x1 * x0 +
      TwoTermTotalEta1 rm ε1 x0hat what x1 * w * x1 := by
  let m := rm.flMul what x1
  let δm := rm.mulError what x1
  let δa := rm.addError x0hat m
  have hm : m = (what * x1) * (1 + δm) := by
    exact rm.flMul_eq what x1
  have ha : rm.flAdd x0hat m = (x0hat + m) * (1 + δa) := by
    exact rm.flAdd_eq x0hat m
  change rm.flAdd x0hat m =
    (1 + ε0) * (1 + δa) * x0 +
      (1 + ε1) * (1 + δm) * (1 + δa) * w * x1
  rw [ha, hm, hx0, hw]
  ring

noncomputable def StageIILinearizedStep
    (rm : ScalarRoundModel)
    (theta beta gamma alpha : ℕ → ℂ) (n k : ℕ) (a z : ℕ → ℂ) : ℕ → ℂ :=
  fun i =>
    if i = k then
      let x0 := a k
      let w1 := rm.flSub (beta 0) (alpha k)
      let x1 := a (k + 1)
      let w2 := rm.flDiv (gamma 1) (theta 1)
      let x2 := a (k + 2)
      ThreeTermTotalEta0 rm 0 x0 w1 x1 w2 x2 * z k +
        ThreeTermTotalEta1 rm
            (rm.subError (beta 0) (alpha k)) x0 w1 x1 w2 x2 *
          (beta 0 - alpha k) * z (k + 1) +
        ThreeTermTotalEta2 rm
            (rm.divError (gamma 1) (theta 1)) x0 w1 x1 w2 x2 *
          (gamma 1 / theta 1) * z (k + 2)
    else if k < i ∧ i + 2 ≤ n then
      let j := i - k
      let x0 := rm.flDiv (a i) (theta (j - 1))
      let w1 := rm.flSub (beta j) (alpha k)
      let x1 := a (i + 1)
      let w2 := rm.flDiv (gamma (j + 1)) (theta (j + 1))
      let x2 := a (i + 2)
      ThreeTermTotalEta0 rm
            (rm.divError (a i) (theta (j - 1))) x0 w1 x1 w2 x2 *
          (z i / theta (j - 1)) +
        ThreeTermTotalEta1 rm
            (rm.subError (beta j) (alpha k)) x0 w1 x1 w2 x2 *
          (beta j - alpha k) * z (i + 1) +
        ThreeTermTotalEta2 rm
            (rm.divError (gamma (j + 1)) (theta (j + 1))) x0 w1 x1 w2 x2 *
          (gamma (j + 1) / theta (j + 1)) * z (i + 2)
    else if i = n - 1 then
      let x0 := rm.flDiv (a (n - 1)) (theta (n - k - 2))
      let w := rm.flSub (beta (n - k - 1)) (alpha k)
      TwoTermTotalEta0 rm
            (rm.divError (a (n - 1)) (theta (n - k - 2))) x0 w (a n) *
          (z (n - 1) / theta (n - k - 2)) +
        TwoTermTotalEta1 rm
            (rm.subError (beta (n - k - 1)) (alpha k)) x0 w (a n) *
          (beta (n - k - 1) - alpha k) * z n
    else if i = n then
      (1 + rm.divError (a n) (theta (n - k - 1))) *
        (z n / theta (n - k - 1))
    else
      z i

theorem StageIILinearizedStep_actual
    (rm : ScalarRoundModel)
    (theta beta gamma alpha : ℕ → ℂ) (n k : ℕ) (a : ℕ → ℂ) :
    StageIILinearizedStep rm theta beta gamma alpha n k a a =
      RoundedStageIIStep rm theta beta gamma alpha n k a := by
  funext i
  simp only [StageIILinearizedStep,
    RoundedStageIIStep]
  split_ifs with h0 h1 h2 h3
  · symm
    apply RoundedThreeTerm_precomputed_linearized
    · ring
    · exact rm.flSub_eq _ _
    · exact rm.flDiv_eq _ _
  · symm
    apply RoundedThreeTerm_precomputed_linearized
    · exact rm.flDiv_eq _ _
    · exact rm.flSub_eq _ _
    · exact rm.flDiv_eq _ _
  · symm
    apply RoundedTwoTerm_precomputed_linearized
    · exact rm.flDiv_eq _ _
    · exact rm.flSub_eq _ _
  · rw [ScalarRoundModel.flDiv_eq]
    ring
  · rfl

noncomputable def RoundedStageIIUpperLinear
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun z := fun i => StageIILinearizedStep rm theta beta gamma
    (finExtend alpha) n k (finExtend a)
      (finExtend z) i
  map_add' z w := by
    funext i
    rw [FinExtend_add]
    simp only [StageIILinearizedStep, Pi.add_apply]
    split_ifs <;> ring
  map_smul' s z := by
    funext i
    rw [FinExtend_smul]
    simp only [StageIILinearizedStep, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

noncomputable def RoundedStageIIUpperFactor
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  LinearMap.toMatrix' (RoundedStageIIUpperLinear
    rm theta beta gamma alpha a k)

theorem roundedStageIIUpperFactor_mulVec
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    (RoundedStageIIUpperFactor rm theta beta gamma alpha a k).mulVec a =
      fun i : Fin (n + 1) => RoundedStageIIStep rm
        theta beta gamma (finExtend alpha) n k
          (finExtend a) i := by
  simp only [RoundedStageIIUpperFactor,
    LinearMap.toMatrix'_mulVec,
    RoundedStageIIUpperLinear]
  change (fun i : Fin (n + 1) =>
      StageIILinearizedStep rm theta beta gamma
        (finExtend alpha) n k (finExtend a)
          (finExtend a) i) = _
  funext i
  exact congrFun (StageIILinearizedStep_actual rm theta beta gamma
    (finExtend alpha) n k (finExtend a)) i

theorem eta_mul_sub_self_norm_le
    (η c : ℂ) (q : ℝ) (hη : ‖η - 1‖ ≤ q) :
    ‖η * c - c‖ ≤ q * ‖c‖ := by
  rw [show η * c - c = (η - 1) * c by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right hη (norm_nonneg c)

noncomputable def RoundedStageIIDelta
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (k : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  RoundedStageIIUpperFactor rm theta beta gamma alpha a k -
    StageIIUpperFactor theta beta gamma alpha k

theorem roundedStageIIDelta_bound
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (k : ℕ) (hk : k < n) :
    ∀ i j,
      ‖RoundedStageIIDelta rm theta beta gamma alpha a k i j‖ ≤
        ((1 + rm.u) ^ 4 - 1) *
          ‖StageIIUpperFactor theta beta gamma alpha k i j‖ := by
  intro i j
  let z : ℕ → ℂ := finExtend (Pi.single j 1)
  have hz (m : ℕ) : z m = if m = (j : ℕ) then 1 else 0 := by
    simp [z]
  rw [RoundedStageIIDelta, Matrix.sub_apply,
    RoundedStageIIUpperFactor, StageIIUpperFactor,
    LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  change ‖StageIILinearizedStep rm theta beta gamma
      (finExtend alpha) n k (finExtend a) z i -
      printedStageIIStep theta beta gamma
        (finExtend alpha) n k z i‖ ≤
    ((1 + rm.u) ^ 4 - 1) *
      ‖printedStageIIStep theta beta gamma
        (finExtend alpha) n k z i‖
  simp only [StageIILinearizedStep,
    printedStageIIStep]
  split_ifs with hi hinter hlast hn
  · by_cases hj0 : (j : ℕ) = k
    · have hj1 : k + 1 ≠ (j : ℕ) := by omega
      have hj2 : k + 2 ≠ (j : ℕ) := by omega
      rw [hz k, hz (k + 1), hz (k + 2)]
      simp [hj0.symm]
      apply ThreeTermTotalEta0_sub_one_norm_le
      simpa using rm.u_nonneg
    · by_cases hj1 : (j : ℕ) = k + 1
      · have hj0' : k ≠ (j : ℕ) := by omega
        have hj2 : k + 2 ≠ (j : ℕ) := by omega
        rw [hz k, hz (k + 1), hz (k + 2)]
        simp [hj0', hj1.symm, hj2]
        apply eta_mul_sub_self_norm_le
        exact ThreeTermTotalEta1_sub_one_norm_le rm _ _ _ _ _ _
          (rm.subError_bound _ _)
      · by_cases hj2 : (j : ℕ) = k + 2
        · have hj0' : k ≠ (j : ℕ) := by omega
          have hj1' : k + 1 ≠ (j : ℕ) := by omega
          rw [hz k, hz (k + 1), hz (k + 2)]
          simp [hj0', hj1', hj2.symm]
          rw [← norm_div]
          apply eta_mul_sub_self_norm_le
          exact ThreeTermTotalEta2_sub_one_norm_le rm _ _ _ _ _ _
            (rm.divError_bound _ _)
        · have hj0' : k ≠ (j : ℕ) := Ne.symm hj0
          have hj1' : k + 1 ≠ (j : ℕ) := Ne.symm hj1
          have hj2' : k + 2 ≠ (j : ℕ) := Ne.symm hj2
          rw [hz k, hz (k + 1), hz (k + 2)]
          simp [hj0', hj1', hj2']
  · by_cases hj0 : (j : ℕ) = (i : ℕ)
    · have hj1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
      have hj2 : (i : ℕ) + 2 ≠ (j : ℕ) := by omega
      rw [hz i, hz ((i : ℕ) + 1), hz ((i : ℕ) + 2)]
      simp [hj0.symm]
      rw [← norm_inv]
      apply eta_mul_sub_self_norm_le
      exact ThreeTermTotalEta0_sub_one_norm_le rm _ _ _ _ _ _
        (rm.divError_bound _ _)
    · by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
      · have hj0' : (i : ℕ) ≠ (j : ℕ) := by omega
        have hj2 : (i : ℕ) + 2 ≠ (j : ℕ) := by omega
        rw [hz i, hz ((i : ℕ) + 1), hz ((i : ℕ) + 2)]
        simp [hj0', hj1.symm, hj2]
        apply eta_mul_sub_self_norm_le
        exact ThreeTermTotalEta1_sub_one_norm_le rm _ _ _ _ _ _
          (rm.subError_bound _ _)
      · by_cases hj2 : (j : ℕ) = (i : ℕ) + 2
        · have hj0' : (i : ℕ) ≠ (j : ℕ) := by omega
          have hj1' : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
          rw [hz i, hz ((i : ℕ) + 1), hz ((i : ℕ) + 2)]
          simp [hj0', hj1', hj2.symm]
          rw [← norm_div]
          apply eta_mul_sub_self_norm_le
          exact ThreeTermTotalEta2_sub_one_norm_le rm _ _ _ _ _ _
            (rm.divError_bound _ _)
        · have hj0' : (i : ℕ) ≠ (j : ℕ) := Ne.symm hj0
          have hj1' : (i : ℕ) + 1 ≠ (j : ℕ) := Ne.symm hj1
          have hj2' : (i : ℕ) + 2 ≠ (j : ℕ) := Ne.symm hj2
          rw [hz i, hz ((i : ℕ) + 1), hz ((i : ℕ) + 2)]
          simp [hj0', hj1', hj2']
  · by_cases hj0 : (j : ℕ) = n - 1
    · have hnpos : 0 < n := by omega
      have hj1 : n ≠ (j : ℕ) := by omega
      have hnprev : n ≠ n - 1 := by omega
      rw [hz (n - 1), hz n]
      simp [hj0.symm, hj1]
      rw [← norm_inv]
      apply eta_mul_sub_self_norm_le
      exact TwoTermTotalEta0_sub_one_norm_le rm _ _ _ _
        (rm.divError_bound _ _)
    · by_cases hj1 : (j : ℕ) = n
      · have hnpos : 0 < n := by omega
        have hj0' : n - 1 ≠ (j : ℕ) := by omega
        have hprevn : n - 1 ≠ n := by omega
        have hjprev : (j : ℕ) - 1 ≠ (j : ℕ) := by omega
        rw [hz (n - 1), hz n]
        simp [hj1.symm, hjprev]
        apply eta_mul_sub_self_norm_le
        exact TwoTermTotalEta1_sub_one_norm_le rm _ _ _ _
          (rm.subError_bound _ _)
      · have hj0' : n - 1 ≠ (j : ℕ) := Ne.symm hj0
        have hj1' : n ≠ (j : ℕ) := Ne.symm hj1
        rw [hz (n - 1), hz n]
        simp [hj0', hj1']
  · by_cases hj : (j : ℕ) = n
    · rw [hz n]
      simp [hj.symm]
      have hq : rm.u ≤ (1 + rm.u) ^ 4 - 1 := by
        have hu := rm.u_nonneg
        nlinarith [sq_nonneg rm.u, mul_nonneg hu (sq_nonneg rm.u)]
      rw [← norm_inv]
      apply eta_mul_sub_self_norm_le
      simpa using (rm.divError_bound _ _).trans hq
    · have hj' : n ≠ (j : ℕ) := Ne.symm hj
      rw [hz n]
      simp [hj']
  · simp
    exact mul_nonneg
      (sub_nonneg.mpr (one_le_pow₀ (by linarith [rm.u_nonneg])))
      (norm_nonneg _)

/-- produced from the actual rounded Stage-II operation
graph.  The perturbation matrix is extracted from the primitive rounding
witnesses and is not supplied as an assumption. -/
theorem actual_stageII
    (rm : ScalarRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (k : ℕ) (hk : k < n) :
    (StageIIUpperFactor theta beta gamma alpha k +
        RoundedStageIIDelta rm theta beta gamma alpha a k).mulVec a =
      (fun i : Fin (n + 1) => RoundedStageIIStep rm
        theta beta gamma (finExtend alpha) n k
          (finExtend a) i) ∧
    ∀ i j,
      ‖RoundedStageIIDelta rm theta beta gamma alpha a k i j‖ ≤
        ((1 + rm.u) ^ 4 - 1) *
          ‖StageIIUpperFactor theta beta gamma alpha k i j‖ := by
  constructor
  · rw [show StageIIUpperFactor theta beta gamma alpha k +
        RoundedStageIIDelta rm theta beta gamma alpha a k =
      RoundedStageIIUpperFactor rm theta beta gamma alpha a k by
        ext i j
        simp [RoundedStageIIDelta]]
    exact roundedStageIIUpperFactor_mulVec
      rm theta beta gamma alpha a k
  · exact roundedStageIIDelta_bound
      rm theta beta gamma alpha a k hk

/-! ### Factor-product kernel -/

/-- The exact coefficient `c(n,u)`. -/
noncomputable def vandermonde_Coefficient (n : ℕ) (u : ℝ) : ℝ :=
  (1 + u) ^ (7 * n) - 1

/-- The local relative budgets in the relation, in source product
order: the `n` upper factors cost four operations each and the `n` lower
factors cost three. -/
noncomputable def FactorRelativeBudget (u : ℝ) (n : ℕ) :
    Fin (n + n) → ℝ :=
  Fin.append (fun _ : Fin n ↦ (1 + u) ^ 4 - 1)
    (fun _ : Fin n ↦ (1 + u) ^ 3 - 1)

theorem scalarSeqProd_eq_fin_prod (m : ℕ) (a : Fin m → ℝ) :
    scalarSeqProd m a = ∏ i : Fin m, a i := by
  induction m with
  | zero => simp [scalarSeqProd]
  | succ m ih =>
      rw [scalarSeqProd, Fin.prod_univ_succ]
      rw [ih]

/-- The `4n+3n=7n` operation count underlying `c(n,u)`. -/
theorem factorRelativeBudget_product (u : ℝ) (n : ℕ) :
    scalarSeqProd (n + n) (fun r ↦ 1 + FactorRelativeBudget u n r) =
      (1 + u) ^ (7 * n) := by
  rw [scalarSeqProd_eq_fin_prod]
  rw [show (∏ r : Fin (n + n), (1 + FactorRelativeBudget u n r)) =
      (∏ r : Fin (n + n), Fin.append
        (fun _ : Fin n ↦ (1 + u) ^ 4)
        (fun _ : Fin n ↦ (1 + u) ^ 3) r) by
    apply Finset.prod_congr rfl
    intro r _hr
    refine Fin.addCases ?_ ?_ r
    · intro i
      rw [FactorRelativeBudget, Fin.append_left, Fin.append_left]
      ring
    · intro i
      rw [FactorRelativeBudget, Fin.append_right, Fin.append_right]
      ring]
  rw [fin_prod_append]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- 's step for a real specialization of the exact
factor sequence.  Unlike the removed target-bearing certificate, the premises
are only the local; the complete product error and
the sharp `(1+u)^(7n)-1` coefficient are derived here. -/
theorem factor_product_bound
    (dim n : ℕ)
    (X deltaX : Fin (n + n) → Fin dim → Fin dim → ℝ)
    (u : ℝ) (hu : 0 ≤ u)
    (hdeltaX : ∀ r i j,
      |deltaX r i j| ≤ FactorRelativeBudget u n r * |X r i j|) :
    ∀ i j,
      |matSeqProd dim (n + n)
          (fun r i j ↦ X r i j + deltaX r i j) i j -
        matSeqProd dim (n + n) X i j| ≤
      vandermonde_Coefficient n u *
        matSeqProd dim (n + n) (fun r ↦ absMatrix dim (X r)) i j := by
  have hscale : ∀ r, 0 ≤ FactorRelativeBudget u n r := by
    intro r
    refine Fin.addCases ?_ ?_ r
    · intro k
      rw [FactorRelativeBudget, Fin.append_left]
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1 + u))
    · intro k
      rw [FactorRelativeBudget, Fin.append_right]
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1 + u))
  intro i j
  have h := matSeqProd_componentwise_perturbation_bound dim (n + n)
    X deltaX (FactorRelativeBudget u n) hscale hdeltaX i j
  rw [factorRelativeBudget_product] at h
  simpa [vandermonde_Coefficient] using h

/-- Left-to-right product of complex square matrices. -/
noncomputable def ComplexMatSeqProd (d : ℕ) : (m : ℕ) →
    (Fin m → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | m + 1, X => X 0 * ComplexMatSeqProd d m (fun r => X r.succ)

/-- Entrywise norm of a complex matrix, as a nonnegative real matrix. -/
noncomputable def NormMatrix {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) : Fin d → Fin d → ℝ :=
  fun i j => ‖A i j‖

/-- Complex analogue of the absolute-value half of the. -/
theorem ComplexMatSeqProd_norm_perturbed_le
    (d m : ℕ) (X ΔX : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (δ : Fin m → ℝ) (hδ : ∀ r, 0 ≤ δ r)
    (hΔ : ∀ r i j, ‖ΔX r i j‖ ≤ δ r * ‖X r i j‖) :
    ∀ i j,
      ‖ComplexMatSeqProd d m (fun r => X r + ΔX r) i j‖ ≤
        scalarSeqProd m (fun r => 1 + δ r) *
          matSeqProd d m (fun r => NormMatrix (X r)) i j := by
  induction m with
  | zero =>
      intro i j
      simp only [ComplexMatSeqProd, scalarSeqProd, matSeqProd,
        Matrix.one_apply, one_mul]
      unfold idMatrix
      split <;> simp
  | succ m ih =>
      intro i j
      let tailPert : Fin m → Matrix (Fin d) (Fin d) ℂ :=
        fun r => X r.succ + ΔX r.succ
      let tailAbs : Fin m → Fin d → Fin d → ℝ :=
        fun r => NormMatrix (X r.succ)
      let tailScale : ℝ := scalarSeqProd m (fun r => 1 + δ r.succ)
      have htail : ∀ k j,
          ‖ComplexMatSeqProd d m tailPert k j‖ ≤
            tailScale * matSeqProd d m tailAbs k j := by
        intro k j
        simpa [tailPert, tailAbs, tailScale] using
          ih (fun r => X r.succ) (fun r => ΔX r.succ)
            (fun r => δ r.succ) (fun r => hδ r.succ)
            (fun r => hΔ r.succ) k j
      have hhead : ∀ k,
          ‖X 0 i k + ΔX 0 i k‖ ≤ (1 + δ 0) * ‖X 0 i k‖ := by
        intro k
        calc
          ‖X 0 i k + ΔX 0 i k‖ ≤ ‖X 0 i k‖ + ‖ΔX 0 i k‖ := norm_add_le _ _
          _ ≤ ‖X 0 i k‖ + δ 0 * ‖X 0 i k‖ := by
            linarith [hΔ 0 i k]
          _ = (1 + δ 0) * ‖X 0 i k‖ := by ring
      unfold ComplexMatSeqProd
      rw [Matrix.mul_apply]
      calc
        ‖∑ k : Fin d,
            (X 0 i k + ΔX 0 i k) *
              ComplexMatSeqProd d m tailPert k j‖
            ≤ ∑ k : Fin d,
                ‖(X 0 i k + ΔX 0 i k) *
                  ComplexMatSeqProd d m tailPert k j‖ :=
              norm_sum_le _ _
        _ = ∑ k : Fin d,
              ‖X 0 i k + ΔX 0 i k‖ *
                ‖ComplexMatSeqProd d m tailPert k j‖ := by
              apply Finset.sum_congr rfl
              intro k _
              rw [norm_mul]
        _ ≤ ∑ k : Fin d,
              ((1 + δ 0) * ‖X 0 i k‖) *
                (tailScale * matSeqProd d m tailAbs k j) := by
              apply Finset.sum_le_sum
              intro k _
              exact mul_le_mul (hhead k) (htail k j)
                (norm_nonneg _) (mul_nonneg (by linarith [hδ 0]) (norm_nonneg _))
        _ = (1 + δ 0) * tailScale *
              (∑ k : Fin d, NormMatrix (X 0) i k *
                matSeqProd d m tailAbs k j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              simp [NormMatrix]
              ring
        _ = scalarSeqProd (m + 1) (fun r => 1 + δ r) *
              matSeqProd d (m + 1)
                (fun r => NormMatrix (X r)) i j := by
              change (1 + δ 0) * tailScale *
                    (∑ k : Fin d, NormMatrix (X 0) i k *
                      matSeqProd d m tailAbs k j) =
                ((1 + δ 0) * tailScale) *
                    (∑ k : Fin d, NormMatrix (X 0) i k *
                      matSeqProd d m tailAbs k j)
              ring

/-- Complex componentwise form of the. -/
theorem ComplexMatSeqProd_componentwise_perturbation_bound
    (d m : ℕ) (X ΔX : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (δ : Fin m → ℝ) (hδ : ∀ r, 0 ≤ δ r)
    (hΔ : ∀ r i j, ‖ΔX r i j‖ ≤ δ r * ‖X r i j‖) :
    ∀ i j,
      ‖ComplexMatSeqProd d m (fun r => X r + ΔX r) i j -
        ComplexMatSeqProd d m X i j‖ ≤
        (scalarSeqProd m (fun r => 1 + δ r) - 1) *
          matSeqProd d m (fun r => NormMatrix (X r)) i j := by
  induction m with
  | zero =>
      intro i j
      simp [ComplexMatSeqProd, scalarSeqProd, matSeqProd]
  | succ m ih =>
      intro i j
      let tailX : Fin m → Matrix (Fin d) (Fin d) ℂ := fun r => X r.succ
      let tailΔ : Fin m → Matrix (Fin d) (Fin d) ℂ := fun r => ΔX r.succ
      let tailPert : Fin m → Matrix (Fin d) (Fin d) ℂ :=
        fun r => X r.succ + ΔX r.succ
      let tailAbs : Fin m → Fin d → Fin d → ℝ :=
        fun r => NormMatrix (X r.succ)
      let tailScale : ℝ := scalarSeqProd m (fun r => 1 + δ r.succ)
      have htail_abs : ∀ k j,
          ‖ComplexMatSeqProd d m tailPert k j‖ ≤
            tailScale * matSeqProd d m tailAbs k j := by
        intro k j
        simpa [tailX, tailΔ, tailPert, tailAbs, tailScale] using
          ComplexMatSeqProd_norm_perturbed_le d m tailX tailΔ
            (fun r => δ r.succ) (fun r => hδ r.succ)
              (fun r => hΔ r.succ) k j
      have htail_err : ∀ k j,
          ‖ComplexMatSeqProd d m tailPert k j -
              ComplexMatSeqProd d m tailX k j‖ ≤
            (tailScale - 1) * matSeqProd d m tailAbs k j := by
        intro k j
        simpa [tailX, tailΔ, tailPert, tailAbs, tailScale] using
          ih tailX tailΔ (fun r => δ r.succ) (fun r => hδ r.succ)
            (fun r => hΔ r.succ) k j
      have htailScale_one : 1 ≤ tailScale := by
        exact one_le_scalarSeqProd m (fun r => 1 + δ r.succ)
          (fun r => by linarith [hδ r.succ])
      have hterm : ∀ k : Fin d,
          ‖(X 0 i k + ΔX 0 i k) *
                ComplexMatSeqProd d m tailPert k j -
              X 0 i k * ComplexMatSeqProd d m tailX k j‖ ≤
            ‖ΔX 0 i k‖ *
                ‖ComplexMatSeqProd d m tailPert k j‖ +
              ‖X 0 i k‖ *
                ‖ComplexMatSeqProd d m tailPert k j -
                  ComplexMatSeqProd d m tailX k j‖ := by
        intro k
        rw [show (X 0 i k + ΔX 0 i k) *
                ComplexMatSeqProd d m tailPert k j -
              X 0 i k * ComplexMatSeqProd d m tailX k j =
            ΔX 0 i k * ComplexMatSeqProd d m tailPert k j +
              X 0 i k *
                (ComplexMatSeqProd d m tailPert k j -
                  ComplexMatSeqProd d m tailX k j) by ring]
        calc
          ‖ΔX 0 i k * ComplexMatSeqProd d m tailPert k j +
              X 0 i k *
                (ComplexMatSeqProd d m tailPert k j -
                  ComplexMatSeqProd d m tailX k j)‖ ≤
              ‖ΔX 0 i k * ComplexMatSeqProd d m tailPert k j‖ +
                ‖X 0 i k *
                  (ComplexMatSeqProd d m tailPert k j -
                    ComplexMatSeqProd d m tailX k j)‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      calc
        ‖ComplexMatSeqProd d (m + 1)
              (fun r => X r + ΔX r) i j -
            ComplexMatSeqProd d (m + 1) X i j‖ ≤
            ∑ k : Fin d,
              ‖(X 0 i k + ΔX 0 i k) *
                    ComplexMatSeqProd d m tailPert k j -
                  X 0 i k *
                    ComplexMatSeqProd d m tailX k j‖ := by
              simp only [ComplexMatSeqProd, Matrix.add_apply,
                Matrix.mul_apply]
              rw [← Finset.sum_sub_distrib]
              exact norm_sum_le _ _
        _ ≤ ∑ k : Fin d,
              (‖ΔX 0 i k‖ *
                  ‖ComplexMatSeqProd d m tailPert k j‖ +
                ‖X 0 i k‖ *
                  ‖ComplexMatSeqProd d m tailPert k j -
                    ComplexMatSeqProd d m tailX k j‖) := by
              apply Finset.sum_le_sum
              intro k _
              exact hterm k
        _ = (∑ k : Fin d,
              ‖ΔX 0 i k‖ *
                ‖ComplexMatSeqProd d m tailPert k j‖) +
            ∑ k : Fin d,
              ‖X 0 i k‖ *
                ‖ComplexMatSeqProd d m tailPert k j -
                  ComplexMatSeqProd d m tailX k j‖ := by
              rw [Finset.sum_add_distrib]
        _ ≤ (∑ k : Fin d,
              (δ 0 * ‖X 0 i k‖) *
                (tailScale * matSeqProd d m tailAbs k j)) +
            ∑ k : Fin d,
              ‖X 0 i k‖ *
                ((tailScale - 1) * matSeqProd d m tailAbs k j) := by
              apply add_le_add <;> apply Finset.sum_le_sum <;> intro k _
              · calc
                  ‖ΔX 0 i k‖ *
                      ‖ComplexMatSeqProd d m tailPert k j‖ ≤
                    (δ 0 * ‖X 0 i k‖) *
                      ‖ComplexMatSeqProd d m tailPert k j‖ :=
                        mul_le_mul_of_nonneg_right (hΔ 0 i k) (norm_nonneg _)
                  _ ≤ (δ 0 * ‖X 0 i k‖) *
                      (tailScale * matSeqProd d m tailAbs k j) :=
                        mul_le_mul_of_nonneg_left (htail_abs k j)
                          (mul_nonneg (hδ 0) (norm_nonneg _))
              · exact mul_le_mul_of_nonneg_left (htail_err k j) (norm_nonneg _)
        _ = (δ 0 * tailScale + (tailScale - 1)) *
              (∑ k : Fin d, NormMatrix (X 0) i k *
                matSeqProd d m tailAbs k j) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro k _
              simp [NormMatrix]
              ring
        _ = (scalarSeqProd (m + 1) (fun r => 1 + δ r) - 1) *
              matSeqProd d (m + 1)
                (fun r => NormMatrix (X r)) i j := by
              change (δ 0 * tailScale + (tailScale - 1)) *
                    (∑ k : Fin d, NormMatrix (X 0) i k *
                      matSeqProd d m tailAbs k j) =
                (((1 + δ 0) * tailScale) - 1) *
                    (∑ k : Fin d, NormMatrix (X 0) i k *
                      matSeqProd d m tailAbs k j)
              ring

theorem ComplexMatSeqProd_cons {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ)
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ComplexMatSeqProd d (m + 1) (Fin.cons A X) =
      A * ComplexMatSeqProd d m X := by
  rfl

theorem ComplexMatSeqProd_snoc {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ComplexMatSeqProd d (m + 1) (Fin.snoc X A) =
      ComplexMatSeqProd d m X * A := by
  induction m with
  | zero =>
      change (Fin.snoc X A : Fin 1 → Matrix (Fin d) (Fin d) ℂ)
          (Fin.last 0) * 1 = 1 * A
      rw [Fin.snoc_last]
      simp
  | succ m ih =>
      rw [ComplexMatSeqProd]
      have hhead : (Fin.snoc X A :
          Fin (m + 2) → Matrix (Fin d) (Fin d) ℂ) (0 : Fin (m + 2)) =
          X (0 : Fin (m + 1)) := by
        rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc by rfl,
          Fin.snoc_castSucc]
      have htail : (fun r : Fin (m + 1) =>
          (Fin.snoc X A : Fin (m + 2) → Matrix (Fin d) (Fin d) ℂ) r.succ) =
          (Fin.snoc (fun r : Fin m => X r.succ) A :
            Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ) := by
        funext r
        refine Fin.lastCases ?_ (fun q => ?_) r
        · rw [show (Fin.last m).succ = Fin.last (m + 1) by
              apply Fin.ext
              simp,
            Fin.snoc_last, Fin.snoc_last]
        · rw [show q.castSucc.succ = q.succ.castSucc by
              apply Fin.ext
              rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [hhead, htail, ih]
      change X 0 *
          (ComplexMatSeqProd d m (fun r => X r.succ) * A) =
        (X 0 * ComplexMatSeqProd d m (fun r => X r.succ)) * A
      exact (Matrix.mul_assoc _ _ _).symm

theorem ComplexMatSeqProd_append {d m n : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (Y : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ComplexMatSeqProd d (m + n) (Fin.append X Y) =
      ComplexMatSeqProd d m X *
        ComplexMatSeqProd d n Y := by
  induction n with
  | zero =>
      have hxy : Fin.append X Y = X := by
        funext r
        change Fin.append X Y (Fin.castAdd 0 r) = X r
        exact Fin.append_left X Y r
      rw [hxy]
      simp [ComplexMatSeqProd]
  | succ n ih =>
      let Y0 : Fin n → Matrix (Fin d) (Fin d) ℂ :=
        fun r => Y r.castSucc
      let A : Matrix (Fin d) (Fin d) ℂ := Y (Fin.last n)
      have hy : Y = Fin.snoc Y0 A := by
        funext r
        refine Fin.lastCases ?_ (fun q => ?_) r <;> simp [Y0, A]
      have happ : Fin.append X (Fin.snoc Y0 A) =
          (Fin.snoc (Fin.append X Y0) A :
            Fin (m + n + 1) → Matrix (Fin d) (Fin d) ℂ) := by
        funext r
        refine Fin.lastCases ?_ (fun q => ?_) r
        · calc
            Fin.append X (Fin.snoc Y0 A) (Fin.last (m + n)) =
                Fin.append X (Fin.snoc Y0 A)
                  (Fin.natAdd m (Fin.last n)) := by
                    congr 2
            _ = (Fin.snoc Y0 A :
                  Fin (n + 1) → Matrix (Fin d) (Fin d) ℂ) (Fin.last n) :=
                  Fin.append_right X (Fin.snoc Y0 A) (Fin.last n)
            _ = A := @Fin.snoc_last n
              (fun _ : Fin (n + 1) => Matrix (Fin d) (Fin d) ℂ) A Y0
            _ = (Fin.snoc (Fin.append X Y0) A :
                  Fin (m + n + 1) → Matrix (Fin d) (Fin d) ℂ)
                    (Fin.last (m + n)) := by
                  have hlast :
                      (Fin.snoc (Fin.append X Y0) A :
                        Fin (m + n + 1) → Matrix (Fin d) (Fin d) ℂ)
                          (Fin.last (m + n)) = A :=
                    @Fin.snoc_last (m + n)
                      (fun _ : Fin (m + n + 1) =>
                        Matrix (Fin d) (Fin d) ℂ) A (Fin.append X Y0)
                  exact hlast.symm
        · refine Fin.addCases ?_ ?_ q
          · intro k
            rw [Fin.snoc_castSucc]
            rw [show (Fin.castAdd n k).castSucc = Fin.castAdd (n + 1) k by
              apply Fin.ext
              rfl]
            rw [Fin.append_left, Fin.append_left]
          · intro k
            rw [Fin.snoc_castSucc, Fin.append_right]
            rw [show (Fin.natAdd m k).castSucc = Fin.natAdd m k.castSucc by
              apply Fin.ext
              rfl]
            rw [Fin.append_right, Fin.snoc_castSucc]
      rw [hy, happ]
      change ComplexMatSeqProd d ((m + n) + 1)
          (Fin.snoc (Fin.append X Y0) A) =
        ComplexMatSeqProd d m X *
          ComplexMatSeqProd d (n + 1) (Fin.snoc Y0 A)
      rw [ComplexMatSeqProd_snoc,
        ih, ComplexMatSeqProd_snoc, Matrix.mul_assoc]

/-- Exact lower factors in product order `L_{s-1},...,L_0`. -/
noncomputable def ExactStageILowerFactorSeq {N : ℕ}
    (alpha : Fin N → ℂ) : (s : ℕ) → Fin s → Matrix (Fin N) (Fin N) ℂ
  | 0 => Fin.elim0
  | k + 1 => Fin.cons (StageILowerFactor alpha k)
      (ExactStageILowerFactorSeq alpha k)

/-- Actual rounded lower factors, with each factor extracted at the state on
which its primitive Stage-I sweep acts. -/
noncomputable def RoundedStageILowerFactorSeq {N : ℕ}
    (rm : SourceRoundModel) (alpha f : Fin N → ℂ) :
    (s : ℕ) → Fin s → Matrix (Fin N) (Fin N) ℂ
  | 0 => Fin.elim0
  | k + 1 =>
      Fin.cons
        (RoundedStageILowerFactor rm alpha
          (RoundedStageIFin
            rm.toScalarRoundModel alpha f k) k)
        (RoundedStageILowerFactorSeq rm alpha f k)

theorem exactStageILowerFactorSeq_product {N : ℕ}
    (alpha : Fin N → ℂ) (s : ℕ) :
    ComplexMatSeqProd N s
        (ExactStageILowerFactorSeq alpha s) =
      StageILowerProduct alpha s := by
  induction s with
  | zero => rfl
  | succ k ih =>
      rw [ExactStageILowerFactorSeq,
        ComplexMatSeqProd_cons, StageILowerProduct, ih]

theorem roundedStageILowerFactorSeq_mulVec {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha f : Fin N → ℂ) (s : ℕ) :
    (ComplexMatSeqProd N s
      (RoundedStageILowerFactorSeq rm alpha f s)).mulVec f =
        RoundedStageIFin
          rm.toScalarRoundModel alpha f s := by
  induction s with
  | zero =>
      simp [ComplexMatSeqProd,
        RoundedStageIFin]
  | succ k ih =>
      rw [RoundedStageILowerFactorSeq,
        ComplexMatSeqProd_cons,
        ← Matrix.mulVec_mulVec, ih]
      rw [show RoundedStageILowerFactor rm alpha
            (RoundedStageIFin
              rm.toScalarRoundModel alpha f k) k =
          StageILowerFactor alpha k +
            RoundedStageIDelta rm alpha
              (RoundedStageIFin
                rm.toScalarRoundModel alpha f k) k by
        ext i j
        simp [RoundedStageIDelta]]
      simpa [RoundedStageIFin] using
        (actual_stageI rm huround alpha
          (RoundedStageIFin
            rm.toScalarRoundModel alpha f k) k).1

theorem roundedStageILowerFactorSeq_bound {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha f : Fin N → ℂ) (s : ℕ) :
    ∀ r i j,
      ‖RoundedStageILowerFactorSeq rm alpha f s r i j -
          ExactStageILowerFactorSeq alpha s r i j‖ ≤
        ((1 + rm.u) ^ 3 - 1) *
          ‖ExactStageILowerFactorSeq alpha s r i j‖ := by
  induction s with
  | zero => intro r; exact Fin.elim0 r
  | succ k ih =>
      intro r
      refine Fin.cases ?_ (fun q => ?_) r
      · intro i j
        simpa [RoundedStageILowerFactorSeq,
          ExactStageILowerFactorSeq,
          RoundedStageIDelta] using
          (actual_stageI rm huround alpha
            (RoundedStageIFin
              rm.toScalarRoundModel alpha f k) k).2 i j
      · intro i j
        simpa [RoundedStageILowerFactorSeq,
          ExactStageILowerFactorSeq] using ih q i j

/-- Exact upper factors in product order `U_0,...,U_{s-1}`. -/
noncomputable def ExactStageIIUpperFactorSeq
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) :
    (s : ℕ) → Fin s → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (ExactStageIIUpperFactorSeq
      theta beta gamma alpha k)
      (StageIIUpperFactor theta beta gamma alpha k)

/-- Actual rounded upper factors.  Recursion follows the descending execution
order; `Fin.snoc` records the factors in matrix-product order. -/
noncomputable def RoundedStageIIUpperFactorSeq
    (rm : ScalarRoundModel) (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) :
    (s : ℕ) → (Fin (n + 1) → ℂ) →
      Fin s → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  | 0, _ => Fin.elim0
  | k + 1, a =>
      let b : Fin (n + 1) → ℂ := fun i =>
        RoundedStageIIStep rm theta beta gamma
          (finExtend alpha) n k (finExtend a) i
      Fin.snoc (RoundedStageIIUpperFactorSeq rm theta beta gamma
        alpha k b)
        (RoundedStageIIUpperFactor rm theta beta gamma alpha a k)

theorem exactStageIIUpperFactorSeq_product
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (s : ℕ) :
    ComplexMatSeqProd (n + 1) s
        (ExactStageIIUpperFactorSeq theta beta gamma alpha s) =
      StageIIUpperProduct theta beta gamma alpha s := by
  induction s with
  | zero => rfl
  | succ k ih =>
      rw [ExactStageIIUpperFactorSeq,
        ComplexMatSeqProd_snoc, StageIIUpperProduct, ih]

theorem roundedStageIIUpperFactorSeq_mulVec
    (rm : ScalarRoundModel) (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (s : ℕ) (hs : s ≤ n) :
    (ComplexMatSeqProd (n + 1) s
      (RoundedStageIIUpperFactorSeq rm theta beta gamma alpha s a)).mulVec a =
        RoundedStageIIFin rm theta beta gamma alpha s a := by
  induction s generalizing a with
  | zero =>
      simp [ComplexMatSeqProd,
        RoundedStageIIFin]
  | succ k ih =>
      let b : Fin (n + 1) → ℂ := fun i =>
        RoundedStageIIStep rm theta beta gamma
          (finExtend alpha) n k (finExtend a) i
      rw [RoundedStageIIUpperFactorSeq,
        ComplexMatSeqProd_snoc,
        ← Matrix.mulVec_mulVec]
      have hWa :
          (RoundedStageIIUpperFactor rm theta beta gamma alpha a k).mulVec a = b := by
        rw [show RoundedStageIIUpperFactor rm theta beta gamma alpha a k =
            StageIIUpperFactor theta beta gamma alpha k +
              RoundedStageIIDelta rm theta beta gamma alpha a k by
          ext i j
          simp [RoundedStageIIDelta]]
        exact (actual_stageII rm theta beta gamma alpha a k
          (by omega)).1
      rw [hWa]
      change (ComplexMatSeqProd (n + 1) k
        (RoundedStageIIUpperFactorSeq rm theta beta gamma alpha k b)).mulVec b = _
      rw [ih b (by omega)]
      rfl

theorem roundedStageIIUpperFactorSeq_bound
    (rm : ScalarRoundModel) (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha a : Fin (n + 1) → ℂ) (s : ℕ) (hs : s ≤ n) :
    ∀ r i j,
      ‖RoundedStageIIUpperFactorSeq rm theta beta gamma alpha s a r i j -
          ExactStageIIUpperFactorSeq theta beta gamma alpha s r i j‖ ≤
        ((1 + rm.u) ^ 4 - 1) *
          ‖ExactStageIIUpperFactorSeq theta beta gamma alpha s r i j‖ := by
  induction s generalizing a with
  | zero => intro r; exact Fin.elim0 r
  | succ k ih =>
      let b : Fin (n + 1) → ℂ := fun i =>
        RoundedStageIIStep rm theta beta gamma
          (finExtend alpha) n k (finExtend a) i
      intro r
      refine Fin.lastCases ?_ (fun q => ?_) r
      · intro i j
        simpa [RoundedStageIIUpperFactorSeq,
          ExactStageIIUpperFactorSeq,
          RoundedStageIIDelta] using
          (actual_stageII rm theta beta gamma alpha a k
            (by omega)).2 i j
      · intro i j
        simpa [RoundedStageIIUpperFactorSeq,
          ExactStageIIUpperFactorSeq, b] using
          ih b (by omega) q i j

/-- The exact `2n` factor sequence in the product order of the relation. -/
noncomputable def VandermondeFactorizationExactFactorSeq
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) :
    Fin (n + n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Fin.append
    (ExactStageIIUpperFactorSeq theta beta gamma alpha n)
    (ExactStageILowerFactorSeq alpha n)

/-- The actual `2n` rounded factor sequence.  Every matrix is extracted from
the primitive-operation state on which its sweep was executed. -/
noncomputable def RoundedFactorSeq
    (rm : SourceRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    Fin (n + n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let c := RoundedStageIFin
    rm.toScalarRoundModel alpha f n
  Fin.append
    (RoundedStageIIUpperFactorSeq rm.toScalarRoundModel
      theta beta gamma alpha n c)
    (RoundedStageILowerFactorSeq rm alpha f n)

noncomputable def RoundedFactorDelta
    (rm : SourceRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    Fin (n + n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun r => RoundedFactorSeq rm theta beta gamma alpha f r -
    VandermondeFactorizationExactFactorSeq theta beta gamma alpha r

theorem vandermondeFactorizationExactFactorSeq_product
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) :
    ComplexMatSeqProd (n + 1) (n + n)
        (VandermondeFactorizationExactFactorSeq theta beta gamma alpha) =
      factorProduct theta beta gamma alpha := by
  rw [VandermondeFactorizationExactFactorSeq,
    ComplexMatSeqProd_append,
    exactStageIIUpperFactorSeq_product,
    exactStageILowerFactorSeq_product]
  rfl

/-- the product of the actual rounded factors computes the
actual rounded output. -/
theorem actual_rounded_factor_product
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    (ComplexMatSeqProd (n + 1) (n + n)
      (RoundedFactorSeq rm theta beta gamma alpha f)).mulVec f =
        VandermondeFactorizationRounded rm.toScalarRoundModel
          theta beta gamma alpha f := by
  let c := RoundedStageIFin
    rm.toScalarRoundModel alpha f n
  rw [RoundedFactorSeq,
    ComplexMatSeqProd_append,
    ← Matrix.mulVec_mulVec,
    roundedStageILowerFactorSeq_mulVec rm huround]
  change (ComplexMatSeqProd (n + 1) n
      (RoundedStageIIUpperFactorSeq rm.toScalarRoundModel
        theta beta gamma alpha n c)).mulVec c = _
  rw [roundedStageIIUpperFactorSeq_mulVec
    rm.toScalarRoundModel theta beta gamma alpha c n (by omega)]
  rfl

theorem roundedFactorSeq_bound
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    ∀ r i j,
      ‖RoundedFactorDelta rm theta beta gamma alpha f r i j‖ ≤
        FactorRelativeBudget rm.u n r *
          ‖VandermondeFactorizationExactFactorSeq theta beta gamma alpha r i j‖ := by
  intro r
  refine Fin.addCases ?_ ?_ r
  · intro k i j
    simpa [RoundedFactorDelta,
      RoundedFactorSeq,
      VandermondeFactorizationExactFactorSeq,
      FactorRelativeBudget] using
      roundedStageIIUpperFactorSeq_bound
        rm.toScalarRoundModel theta beta gamma alpha
          (RoundedStageIFin
            rm.toScalarRoundModel alpha f n) n (by omega) k i j
  · intro k i j
    simpa only [RoundedFactorDelta,
      RoundedFactorSeq,
      VandermondeFactorizationExactFactorSeq,
      FactorRelativeBudget, Fin.append_right] using!
      roundedStageILowerFactorSeq_bound rm huround alpha f n k i j

/--  at the actual factor-product level, with the exact printed
coefficient `(1+u)^(7n)-1`. -/
theorem actual_factor_product_bound
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    ∀ i j,
      ‖ComplexMatSeqProd (n + 1) (n + n)
            (RoundedFactorSeq rm theta beta gamma alpha f) i j -
          factorProduct theta beta gamma alpha i j‖ ≤
        vandermonde_Coefficient n rm.u *
          matSeqProd (n + 1) (n + n)
            (fun r => NormMatrix
              (VandermondeFactorizationExactFactorSeq theta beta gamma alpha r)) i j := by
  have hscale : ∀ r, 0 ≤ FactorRelativeBudget rm.u n r := by
    intro r
    refine Fin.addCases ?_ ?_ r
    · intro k
      rw [FactorRelativeBudget, Fin.append_left]
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith [rm.u_nonneg]))
    · intro k
      rw [FactorRelativeBudget, Fin.append_right]
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith [rm.u_nonneg]))
  have h := ComplexMatSeqProd_componentwise_perturbation_bound
    (n + 1) (n + n)
    (VandermondeFactorizationExactFactorSeq theta beta gamma alpha)
    (RoundedFactorDelta rm theta beta gamma alpha f)
    (FactorRelativeBudget rm.u n) hscale
    (roundedFactorSeq_bound
      rm huround theta beta gamma alpha f)
  intro i j
  have hij := h i j
  rw [show (fun r =>
        VandermondeFactorizationExactFactorSeq theta beta gamma alpha r +
          RoundedFactorDelta rm theta beta gamma alpha f r) =
      RoundedFactorSeq rm theta beta gamma alpha f by
        funext r
        ext p q
        simp [RoundedFactorDelta]] at hij
  rw [vandermondeFactorizationExactFactorSeq_product,
    factorRelativeBudget_product] at hij
  simpa [vandermonde_Coefficient] using hij

/-- Operational form of. In addition to the sharp
factor-product bound, this endpoint certifies that every division in the
literal rounded graph has a nonzero denominator. In
particular, nonbreakdown is derived from `u < 1`, node branching, and the
source recurrence hypothesis `theta_j ≠ 0`; it is not hidden by Lean's total
division. -/
theorem actual_factor_product_bound_and_nonbreakdown
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    RoundedDivisionsNonzero
        rm.toScalarRoundModel theta alpha ∧
      ∀ i j,
        ‖ComplexMatSeqProd (n + 1) (n + n)
              (RoundedFactorSeq rm theta beta gamma alpha f) i j -
            factorProduct theta beta gamma alpha i j‖ ≤
          vandermonde_Coefficient n rm.u *
            matSeqProd (n + 1) (n + n)
              (fun r => NormMatrix
                (VandermondeFactorizationExactFactorSeq theta beta gamma alpha r)) i j := by
  exact ⟨Rounded_divisions_nonzero
      rm huround theta htheta alpha,
    actual_factor_product_bound
      rm huround theta beta gamma alpha f⟩

/-- for the actual rounded executor. -/
theorem actual_forward_error
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ‖VandermondeFactorizationRounded rm.toScalarRoundModel
          theta beta gamma alpha f i -
        vandermondeFactorizationPrinted theta beta gamma alpha f i‖ ≤
      vandermonde_Coefficient n rm.u *
        ∑ j : Fin (n + 1),
          matSeqProd (n + 1) (n + n)
              (fun r => NormMatrix
                (VandermondeFactorizationExactFactorSeq theta beta gamma alpha r)) i j *
            ‖f j‖ := by
  let R := ComplexMatSeqProd (n + 1) (n + n)
    (RoundedFactorSeq rm theta beta gamma alpha f)
  let E := factorProduct theta beta gamma alpha
  let M := matSeqProd (n + 1) (n + n)
    (fun r => NormMatrix
      (VandermondeFactorizationExactFactorSeq theta beta gamma alpha r))
  rw [← actual_rounded_factor_product rm huround]
  rw [← algorithm_product]
  change ‖R.mulVec f i - E.mulVec f i‖ ≤ _
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ j : Fin (n + 1), (R i j * f j - E i j * f j)‖ ≤
        ∑ j : Fin (n + 1), ‖R i j * f j - E i j * f j‖ := norm_sum_le _ _
    _ = ∑ j : Fin (n + 1), ‖R i j - E i j‖ * ‖f j‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show R i j * f j - E i j * f j = (R i j - E i j) * f j by ring,
        norm_mul]
    _ ≤ ∑ j : Fin (n + 1),
        (vandermonde_Coefficient n rm.u * M i j) * ‖f j‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (actual_factor_product_bound
          rm huround theta beta gamma alpha f i j) (norm_nonneg _)
    _ = vandermonde_Coefficient n rm.u *
        ∑ j : Fin (n + 1), M i j * ‖f j‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-! ### Checkerboard no-cancellation -/

noncomputable def CheckerSign {d : ℕ} (i : Fin d) : ℂ :=
  (-1 : ℂ) ^ (i : ℕ)

def CheckerboardMatrixSign {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, CheckerSign i * A i j * CheckerSign j =
    (‖A i j‖ : ℂ)

theorem checkerSign_sq {d : ℕ} (i : Fin d) :
    CheckerSign i * CheckerSign i = 1 := by
  rw [CheckerSign, ← pow_add]
  rw [show (i : ℕ) + i = 2 * (i : ℕ) by omega, pow_mul]
  simp

theorem checkerSign_norm {d : ℕ} (i : Fin d) :
    ‖CheckerSign i‖ = 1 := by
  simp [CheckerSign]

theorem checkerSign_eq_neg_of_val_eq_succ {d : ℕ}
    (i j : Fin d) (hij : (i : ℕ) = (j : ℕ) + 1) :
    CheckerSign i = -CheckerSign j := by
  simp only [CheckerSign, hij, pow_succ]
  ring

theorem checkerboard_one (d : ℕ) :
    CheckerboardMatrixSign (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply, ite_eq_left rfl]
    simp only [mul_one]
    rw [checkerSign_sq]
    simp
  · rw [Matrix.one_apply, ite_eq_right hij]
    simp

theorem checkerboard_mul_scaled_sum {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : CheckerboardMatrixSign A) (hB : CheckerboardMatrixSign B)
    (i j : Fin d) :
    CheckerSign i * (A * B) i j * CheckerSign j =
      ((∑ k : Fin d, ‖A i k‖ * ‖B k j‖ : ℝ) : ℂ) := by
  change (∀ p q, CheckerSign p * A p q * CheckerSign q =
    (‖A p q‖ : ℂ)) at hA
  change (∀ p q, CheckerSign p * B p q * CheckerSign q =
    (‖B p q‖ : ℂ)) at hB
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  change (∑ k : Fin d,
    CheckerSign i * (A i k * B k j) * CheckerSign j) = _
  rw [show (∑ k : Fin d,
      CheckerSign i * (A i k * B k j) * CheckerSign j) =
    ∑ k : Fin d,
      (CheckerSign i * A i k * CheckerSign k) *
        (CheckerSign k * B k j * CheckerSign j) by
    apply Finset.sum_congr rfl
    intro k _
    rw [show (CheckerSign i * A i k * CheckerSign k) *
          (CheckerSign k * B k j * CheckerSign j) =
        (CheckerSign i * (A i k * B k j) * CheckerSign j) *
          (CheckerSign k * CheckerSign k) by ring,
      checkerSign_sq, mul_one]]
  simp_rw [hA, hB]
  push_cast
  rfl

theorem checkerboard_mul {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : CheckerboardMatrixSign A) (hB : CheckerboardMatrixSign B) :
    CheckerboardMatrixSign (A * B) := by
  intro i j
  let S : ℝ := ∑ k : Fin d, ‖A i k‖ * ‖B k j‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun k _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hscaled := checkerboard_mul_scaled_sum A B hA hB i j
  have hn' : ‖(A * B) i j‖ = S := by
    calc
      ‖(A * B) i j‖ =
          ‖CheckerSign i * (A * B) i j * CheckerSign j‖ := by
            simp [checkerSign_norm]
      _ = ‖(S : ℂ)‖ := congrArg norm hscaled
      _ = S := by simp [hS]
  rw [hscaled]
  exact congrArg Complex.ofReal hn'.symm

theorem checkerboard_mul_norm {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : CheckerboardMatrixSign A) (hB : CheckerboardMatrixSign B)
    (i j : Fin d) :
    ‖(A * B) i j‖ = ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := by
  let S : ℝ := ∑ k : Fin d, ‖A i k‖ * ‖B k j‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun k _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hscaled := checkerboard_mul_scaled_sum A B hA hB i j
  change ‖(A * B) i j‖ = S
  calc
    ‖(A * B) i j‖ =
        ‖CheckerSign i * (A * B) i j * CheckerSign j‖ := by
          simp [checkerSign_norm]
    _ = ‖(S : ℂ)‖ := congrArg norm hscaled
    _ = S := by simp [hS]

theorem checkerboard_complexSeqProd {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ r, CheckerboardMatrixSign (X r)) :
    CheckerboardMatrixSign (ComplexMatSeqProd d m X) := by
  induction m with
  | zero => exact checkerboard_one d
  | succ m ih =>
      rw [ComplexMatSeqProd]
      exact checkerboard_mul _ _ (hX 0)
        (ih (fun r => X r.succ) (fun r => hX r.succ))

/-- No subtractive cancellation in a product of checkerboard factors. -/
theorem checkerboard_complexSeqProd_norm_eq {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ r, CheckerboardMatrixSign (X r)) :
    ∀ i j,
      ‖ComplexMatSeqProd d m X i j‖ =
        matSeqProd d m (fun r => NormMatrix (X r)) i j := by
  induction m with
  | zero =>
      intro i j
      simp only [ComplexMatSeqProd, matSeqProd, Matrix.one_apply]
      unfold idMatrix
      split <;> simp
  | succ m ih =>
      intro i j
      rw [ComplexMatSeqProd]
      rw [checkerboard_mul_norm _ _ (hX 0)
        (checkerboard_complexSeqProd (fun r => X r.succ)
          (fun r => hX r.succ))]
      simp only [matSeqProd, matMul]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (fun r => X r.succ) (fun r => hX r.succ)]
      rfl

/-- 's no-cancellation specialization, stated for
the actual factor sequence.  The next lemmas discharge `hchecker` from the
printed node and recurrence-parameter sign conditions. -/
theorem of_checkerboard
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ)
    (hchecker : ∀ r,
      CheckerboardMatrixSign
        (VandermondeFactorizationExactFactorSeq theta beta gamma alpha r))
    (i : Fin (n + 1)) :
    ‖VandermondeFactorizationRounded rm.toScalarRoundModel
          theta beta gamma alpha f i -
        vandermondeFactorizationPrinted theta beta gamma alpha f i‖ ≤
      vandermonde_Coefficient n rm.u *
        ∑ j : Fin (n + 1),
          ‖factorProduct theta beta gamma alpha i j‖ *
            ‖f j‖ := by
  have hnocancel := checkerboard_complexSeqProd_norm_eq
    (VandermondeFactorizationExactFactorSeq theta beta gamma alpha) hchecker
  have hprod := vandermondeFactorizationExactFactorSeq_product
    theta beta gamma alpha
  have hnc : ∀ p q,
      matSeqProd (n + 1) (n + n)
          (fun r => NormMatrix
            (VandermondeFactorizationExactFactorSeq theta beta gamma alpha r)) p q =
        ‖factorProduct theta beta gamma alpha p q‖ := by
    intro p q
    rw [← hnocancel p q, hprod]
  simpa only [hnc] using actual_forward_error
    rm huround theta beta gamma alpha f i

noncomputable def RealFinToComplex {N : ℕ}
    (x : Fin N → ℝ) : Fin N → ℂ := fun i => x i

theorem StageILastSaved_eq_pred_of_strictMono {N : ℕ}
    (alpha : Fin N → ℝ) (halpha : StrictMono alpha)
    (k j : ℕ) (hjN : j < N) (hkj : k < j) :
    StageILastSaved
        (finExtend (RealFinToComplex alpha)) k (j - 1) =
      j - 1 := by
  cases j with
  | zero => omega
  | succ t =>
      by_cases htk : t ≤ k
      · have hkt : k = t := by omega
        simpa [hkt] using StageILastSaved_eq_k_of_le
          (finExtend (RealFinToComplex alpha)) k t htk
      · cases t with
        | zero => omega
        | succ r =>
            have hrN : r + 1 < N := by omega
            have hsubN : r + 1 - k - 1 < N := by omega
            have hsub : r + 1 - k - 1 < r + 1 := by omega
            have hnode :
                finExtend (RealFinToComplex alpha) (r + 1) ≠
                  finExtend (RealFinToComplex alpha)
                    (r + 1 - k - 1) := by
              simp only [finExtend, hrN, hsubN, dite_true,
                RealFinToComplex]
              intro heq
              have hlt :
                  (⟨r + 1 - k - 1, hsubN⟩ : Fin N) < ⟨r + 1, hrN⟩ := hsub
              exact (ne_of_lt (halpha hlt)) (Complex.ofReal_injective heq.symm)
            simp [StageILastSaved, htk, hnode]

/-- Increasing real nodes make each actual Stage-I factor checkerboard. -/
theorem stageILowerFactor_checkerboard_of_strictMono {N : ℕ}
    (alpha : Fin N → ℝ) (halpha : StrictMono alpha) (k : ℕ) :
    CheckerboardMatrixSign
      (StageILowerFactor (RealFinToComplex alpha) k) := by
  intro i j
  rw [StageILowerFactor, LinearMap.toMatrix'_apply]
  change CheckerSign i *
      stageIStep
        (finExtend (RealFinToComplex alpha))
        (finExtend (Pi.single j 1)) k i *
      CheckerSign j =
    (‖stageIStep
        (finExtend (RealFinToComplex alpha))
        (finExtend (Pi.single j 1)) k i‖ : ℂ)
  by_cases hik : (i : ℕ) ≤ k
  · simp only [stageIStep, hik, if_true]
    rw [FinExtend_apply]
    by_cases hij : i = j
    · subst j
      simp [checkerSign_sq]
    · simp [hij]
  · have hki : k < (i : ℕ) := Nat.lt_of_not_ge hik
    let q : Fin N := ⟨(i : ℕ) - k - 1, by omega⟩
    let p : Fin N := ⟨(i : ℕ) - 1, by omega⟩
    have hqi : q < i := by
      apply Fin.mk_lt_mk.mpr
      change (i : ℕ) - k - 1 < (i : ℕ)
      omega
    have hpi : (p : ℕ) + 1 = (i : ℕ) := by simp [p]; omega
    have hden : 0 < alpha i - alpha q := sub_pos.mpr (halpha hqi)
    have hqext :
        finExtend (RealFinToComplex alpha)
            ((i : ℕ) - k - 1) = (alpha q : ℂ) := by
      change finExtend (RealFinToComplex alpha) (q : ℕ) = _
      rw [FinExtend_apply]
      rfl
    have hnode :
        finExtend (RealFinToComplex alpha) i ≠
          finExtend (RealFinToComplex alpha)
            ((i : ℕ) - k - 1) := by
      rw [FinExtend_apply]
      rw [hqext]
      simp only [RealFinToComplex]
      exact_mod_cast ne_of_gt (halpha hqi)
    have hlast := StageILastSaved_eq_pred_of_strictMono

      alpha halpha k i i.isLt hki
    simp only [stageIStep, hik, if_false, hnode,
      hlast]
    rw [FinExtend_apply]
    have hpExt :
        finExtend (Pi.single j (1 : ℂ) : Fin N → ℂ) ((i : ℕ) - 1) =
          (Pi.single j (1 : ℂ) : Fin N → ℂ) p := by
      change finExtend (Pi.single j (1 : ℂ) : Fin N → ℂ) (p : ℕ) = _
      rw [FinExtend_apply]
    rw [hpExt]
    rw [FinExtend_apply]
    rw [hqext]
    have hireal : RealFinToComplex alpha i = (alpha i : ℂ) := rfl
    rw [hireal]
    have hdiff : (alpha i : ℂ) - (alpha q : ℂ) = ((alpha i - alpha q : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hdiff]
    by_cases hji : j = i
    · subst j
      have hpi_ne : p ≠ i := ne_of_lt (by
        apply Fin.mk_lt_mk.mpr
        change (i : ℕ) - 1 < (i : ℕ)
        omega)
      simp [hpi_ne]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hden]
      calc
        CheckerSign i * (↑(alpha i - alpha q) : ℂ)⁻¹ *
              CheckerSign i =
            (CheckerSign i * CheckerSign i) *
              (↑(alpha i - alpha q) : ℂ)⁻¹ := by ring
        _ = (↑(alpha i - alpha q) : ℂ)⁻¹ := by
          rw [checkerSign_sq]
          ring
    · by_cases hjp : j = p
      · subst j
        have hip : i ≠ p := by exact ne_of_gt (by
          apply Fin.mk_lt_mk.mpr
          change (i : ℕ) - 1 < (i : ℕ)
          omega)
        have hsign : CheckerSign i = -CheckerSign p :=
          checkerSign_eq_neg_of_val_eq_succ i p hpi.symm
        simp [hip, hsign]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hden]
        calc
          -(CheckerSign p *
                (-1 / (↑(alpha i - alpha q) : ℂ)) *
              CheckerSign p) =
              (CheckerSign p * CheckerSign p) *
                (↑(alpha i - alpha q) : ℂ)⁻¹ := by ring
          _ = (↑(alpha i - alpha q) : ℂ)⁻¹ := by
            rw [checkerSign_sq]
            ring
      · have hip : i ≠ j := Ne.symm hji
        have hpj : p ≠ j := Ne.symm hjp
        simp [hip, hpj]

noncomputable def RealNatToComplex (x : ℕ → ℝ) : ℕ → ℂ :=
  fun j => x j

theorem checkerSign_eq_of_val_eq_add_two {d : ℕ}
    (i j : Fin d) (hij : (j : ℕ) = (i : ℕ) + 2) :
    CheckerSign j = CheckerSign i := by
  simp [CheckerSign, hij, pow_add]

theorem checker_entry_same_of_nonneg {d : ℕ}
    (i : Fin d) (x : ℝ) (hx : 0 ≤ x) :
    CheckerSign i * (x : ℂ) * CheckerSign i =
      (‖(x : ℂ)‖ : ℂ) := by
  rw [show CheckerSign i * (x : ℂ) * CheckerSign i =
      (CheckerSign i * CheckerSign i) * (x : ℂ) by ring,
    checkerSign_sq]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

theorem checker_entry_next_of_nonpos {d : ℕ}
    (i j : Fin d) (hij : (j : ℕ) = (i : ℕ) + 1)

    (x : ℝ) (hx : x ≤ 0) :
    CheckerSign i * (x : ℂ) * CheckerSign j =
      (‖(x : ℂ)‖ : ℂ) := by
  have hs : CheckerSign j = -CheckerSign i :=
    checkerSign_eq_neg_of_val_eq_succ j i hij
  rw [hs]
  rw [show CheckerSign i * (x : ℂ) * (-CheckerSign i) =
      -(CheckerSign i * CheckerSign i) * (x : ℂ) by ring,
    checkerSign_sq]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hx]

theorem checker_entry_nextTwo_of_nonneg {d : ℕ}
    (i j : Fin d) (hij : (j : ℕ) = (i : ℕ) + 2)
    (x : ℝ) (hx : 0 ≤ x) :
    CheckerSign i * (x : ℂ) * CheckerSign j =
      (‖(x : ℂ)‖ : ℂ) := by
  rw [checkerSign_eq_of_val_eq_add_two i j hij]
  exact checker_entry_same_of_nonneg i x hx

theorem stageIIUpperFactor_checkerboard_of_signs
    (theta beta gamma : ℕ → ℝ) {n : ℕ} (alpha : Fin (n + 1) → ℝ)
    (htheta : ∀ r, 0 < theta r) (hgamma : ∀ r, 0 ≤ gamma r)
    (hbeta : ∀ r (q : Fin (n + 1)),
      r + (q : ℕ) ≤ n - 1 → beta r ≤ alpha q)
    (k : ℕ) (hk : k < n) :
    CheckerboardMatrixSign
      (StageIIUpperFactor
        (RealNatToComplex theta)
        (RealNatToComplex beta)
        (RealNatToComplex gamma)
        (RealFinToComplex alpha) k) := by
  let kf : Fin (n + 1) := ⟨k, by omega⟩
  have hkext :
      finExtend (RealFinToComplex alpha) k = (alpha kf : ℂ) := by
    change finExtend (RealFinToComplex alpha) (kf : ℕ) = _
    rw [FinExtend_apply]
    rfl
  intro i j
  rw [StageIIUpperFactor, LinearMap.toMatrix'_apply]
  change CheckerSign i *
      printedStageIIStep
        (RealNatToComplex theta)
        (RealNatToComplex beta)
        (RealNatToComplex gamma)
        (finExtend (RealFinToComplex alpha)) n k
        (finExtend (Pi.single j 1)) i *
      CheckerSign j =
    (‖printedStageIIStep
        (RealNatToComplex theta)
        (RealNatToComplex beta)
        (RealNatToComplex gamma)
        (finExtend (RealFinToComplex alpha)) n k
        (finExtend (Pi.single j 1)) i‖ : ℂ)
  simp only [printedStageIIStep]
  split_ifs with hiK hInterior hiLast hiN
  · simp only [FinExtend_single]
    by_cases hj0 : k = (j : ℕ)
    · have hij : i = j := Fin.ext (by omega)
      subst j
      simp [hj0, checkerSign_sq]
    · by_cases hj1 : k + 1 = (j : ℕ)
      · have hx : beta 0 - alpha kf ≤ 0 := by
          have hk_le : k ≤ n - 1 := by omega
          have hb := hbeta 0 kf (by simpa [kf] using hk_le)
          linarith
        have hj2 : k + 2 ≠ (j : ℕ) := by omega
        have hs := checker_entry_next_of_nonpos i j
          (by omega) (beta 0 - alpha kf) hx
        simpa [hj0, hj1, hj2, hkext, RealNatToComplex,
          RealFinToComplex] using hs
      · by_cases hj2 : k + 2 = (j : ℕ)
        · have hx : 0 ≤ gamma 1 / theta 1 :=
            div_nonneg (hgamma 1) (le_of_lt (htheta 1))
          have hs := checker_entry_nextTwo_of_nonneg i j
            (by omega) (gamma 1 / theta 1) hx
          simpa [hj0, hj1, hj2, hkext, RealNatToComplex,
            RealFinToComplex] using hs
        · simp [hj0, hj1, hj2]
  · simp only [FinExtend_single]
    let r := (i : ℕ) - k

    by_cases hj0 : (i : ℕ) = (j : ℕ)
    · have hij : i = j := Fin.ext hj0
      subst j
      have hx : 0 ≤ 1 / theta (r - 1) :=
        div_nonneg (by norm_num) (le_of_lt (htheta (r - 1)))
      have hs := checker_entry_same_of_nonneg i
        (1 / theta (r - 1)) hx
      simpa [r, hj0, RealNatToComplex] using hs
    · by_cases hj1 : (i : ℕ) + 1 = (j : ℕ)
      · have hx : beta r - alpha kf ≤ 0 := by
          have hb := hbeta r kf (by dsimp [r, kf]; omega)
          linarith
        have hj2 : (i : ℕ) + 2 ≠ (j : ℕ) := by omega
        have hs := checker_entry_next_of_nonpos i j
          hj1.symm (beta r - alpha kf) hx
        simpa [r, hj0, hj1, hj2, hkext, RealNatToComplex,
          RealFinToComplex] using hs
      · by_cases hj2 : (i : ℕ) + 2 = (j : ℕ)
        · have hx : 0 ≤ gamma (r + 1) / theta (r + 1) :=
            div_nonneg (hgamma (r + 1)) (le_of_lt (htheta (r + 1)))
          have hs := checker_entry_nextTwo_of_nonneg i j hj2.symm
            (gamma (r + 1) / theta (r + 1)) hx
          simpa [r, hj0, hj1, hj2, hkext, RealNatToComplex,
            RealFinToComplex] using hs
        · simp [hj0, hj1, hj2]
  · simp only [FinExtend_single]
    let r := n - k - 1
    by_cases hj0 : n - 1 = (j : ℕ)
    · have hij : i = j := Fin.ext (by omega)
      subst j
      have hnin : n ≠ (i : ℕ) := by omega
      have hx : 0 ≤ 1 / theta (n - k - 2) :=
        div_nonneg (by norm_num) (le_of_lt (htheta (n - k - 2)))
      have hs := checker_entry_same_of_nonneg i
        (1 / theta (n - k - 2)) hx
      simpa [hj0, hnin, RealNatToComplex] using hs
    · by_cases hj1 : n = (j : ℕ)
      · have hx : beta r - alpha kf ≤ 0 := by
          have hb := hbeta r kf (by dsimp [r, kf]; omega)
          linarith
        have hjprev : (j : ℕ) - 1 ≠ (j : ℕ) := by omega
        have hs := checker_entry_next_of_nonpos i j
          (by omega) (beta r - alpha kf) hx
        simpa [r, hj0, hj1, hjprev, hkext, RealNatToComplex,
          RealFinToComplex] using hs
      · simp [hj0, hj1]
  · simp only [FinExtend_single]
    by_cases hj0 : n = (j : ℕ)
    · have hij : i = j := Fin.ext (by omega)
      subst j
      have hx : 0 ≤ 1 / theta (n - k - 1) :=
        div_nonneg (by norm_num) (le_of_lt (htheta (n - k - 1)))
      have hs := checker_entry_same_of_nonneg i
        (1 / theta (n - k - 1)) hx
      simpa [hj0, RealNatToComplex] using hs
    · simp [hj0]
  · simp only [FinExtend_single]
    by_cases hij : i = j
    · subst j
      simp [checkerSign_sq]
    · have hv : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hv]

theorem exactStageILowerFactorSeq_checkerboard_of_strictMono
    {N : ℕ} (alpha : Fin N → ℝ) (halpha : StrictMono alpha) :
    ∀ (s : ℕ) (r : Fin s),
      CheckerboardMatrixSign
        (ExactStageILowerFactorSeq
          (RealFinToComplex alpha) s r) := by
  intro s
  induction s with
  | zero => intro r; exact Fin.elim0 r
  | succ k ih =>
      intro r
      refine Fin.cases ?_ (fun q => ?_) r
      · simpa [ExactStageILowerFactorSeq] using
          stageILowerFactor_checkerboard_of_strictMono alpha halpha k
      · simpa [ExactStageILowerFactorSeq] using ih q

theorem exactStageIIUpperFactorSeq_checkerboard_of_signs

    (theta beta gamma : ℕ → ℝ) {n : ℕ} (alpha : Fin (n + 1) → ℝ)
    (htheta : ∀ r, 0 < theta r) (hgamma : ∀ r, 0 ≤ gamma r)
    (hbeta : ∀ r (q : Fin (n + 1)),
      r + (q : ℕ) ≤ n - 1 → beta r ≤ alpha q) :
    ∀ (s : ℕ), s ≤ n → ∀ r,
      CheckerboardMatrixSign
        (ExactStageIIUpperFactorSeq
          (RealNatToComplex theta)
          (RealNatToComplex beta)
          (RealNatToComplex gamma)
          (RealFinToComplex alpha) s r) := by
  intro s hs
  induction s with
  | zero => intro r; exact Fin.elim0 r
  | succ k ih =>
      intro r
      refine Fin.lastCases ?_ (fun q => ?_) r
      · simpa [ExactStageIIUpperFactorSeq] using
          stageIIUpperFactor_checkerboard_of_signs
            theta beta gamma alpha htheta hgamma hbeta k (by omega)
      · simpa [ExactStageIIUpperFactorSeq] using ih (by omega) q

theorem vandermondeFactorizationExactFactorSeq_checkerboard_of_signs
    (theta beta gamma : ℕ → ℝ) {n : ℕ} (alpha : Fin (n + 1) → ℝ)
    (halpha : StrictMono alpha)
    (htheta : ∀ r, 0 < theta r) (hgamma : ∀ r, 0 ≤ gamma r)
    (hbeta : ∀ r (q : Fin (n + 1)),
      r + (q : ℕ) ≤ n - 1 → beta r ≤ alpha q) :
    ∀ r,
      CheckerboardMatrixSign
        (VandermondeFactorizationExactFactorSeq
          (RealNatToComplex theta)
          (RealNatToComplex beta)
          (RealNatToComplex gamma)
          (RealFinToComplex alpha) r) := by
  intro r
  refine Fin.addCases ?_ ?_ r
  · intro q
    rw [VandermondeFactorizationExactFactorSeq, Fin.append_left]
    exact exactStageIIUpperFactorSeq_checkerboard_of_signs
      theta beta gamma alpha htheta hgamma hbeta n le_rfl q
  · intro q
    rw [VandermondeFactorizationExactFactorSeq, Fin.append_right]
    exact exactStageILowerFactorSeq_checkerboard_of_strictMono
      alpha halpha n q

/--  from the source's real sign conditions. -/
theorem vandermondeOf_signs
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℝ) {n : ℕ} (alpha : Fin (n + 1) → ℝ)
    (halpha : StrictMono alpha)
    (htheta : ∀ r, 0 < theta r) (hgamma : ∀ r, 0 ≤ gamma r)
    (hbeta : ∀ r (q : Fin (n + 1)),
      r + (q : ℕ) ≤ n - 1 → beta r ≤ alpha q)
    (f : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ‖VandermondeFactorizationRounded rm.toScalarRoundModel
          (RealNatToComplex theta)
          (RealNatToComplex beta)
          (RealNatToComplex gamma)
          (RealFinToComplex alpha) f i -
        vandermondeFactorizationPrinted
          (RealNatToComplex theta)
          (RealNatToComplex beta)
          (RealNatToComplex gamma)
          (RealFinToComplex alpha) f i‖ ≤
      vandermonde_Coefficient n rm.u *
        ∑ j : Fin (n + 1),
          ‖factorProduct
            (RealNatToComplex theta)
            (RealNatToComplex beta)
            (RealNatToComplex gamma)
            (RealFinToComplex alpha) i j‖ * ‖f j‖ := by
  exact of_checkerboard rm huround
    (RealNatToComplex theta)
    (RealNatToComplex beta)
    (RealNatToComplex gamma)
    (RealFinToComplex alpha) f
    (vandermondeFactorizationExactFactorSeq_checkerboard_of_signs
      theta beta gamma alpha halpha htheta hgamma hbeta) i


def MonomialThetaReal (_j : ℕ) : ℝ := 1
def MonomialBetaReal (_j : ℕ) : ℝ := 0
def MonomialGammaReal (_j : ℕ) : ℝ := 0

def ChebyshevThetaReal : ℕ → ℝ
  | 0 => 1
  | _j + 1 => 2
def ChebyshevBetaReal (_j : ℕ) : ℝ := 0
def ChebyshevGammaReal : ℕ → ℝ
  | 0 => 0
  | _j + 1 => 1

noncomputable def LegendreThetaReal (j : ℕ) : ℝ :=
  ((2 : ℝ) * j + 1) / (j + 1)
def LegendreBetaReal (_j : ℕ) : ℝ := 0
noncomputable def LegendreGammaReal (j : ℕ) : ℝ :=
  (j : ℝ) / (j + 1)

def HermiteThetaReal (_j : ℕ) : ℝ := 2
def HermiteBetaReal (_j : ℕ) : ℝ := 0
def HermiteGammaReal (j : ℕ) : ℝ := 2 * j

theorem monomial_real_parameters :
    RealNatToComplex MonomialThetaReal = MonomialTheta ∧
    RealNatToComplex MonomialBetaReal = MonomialBeta ∧
    RealNatToComplex MonomialGammaReal = MonomialGamma := by
  constructor
  · funext j; simp [RealNatToComplex, MonomialThetaReal,
      MonomialTheta]
  constructor
  · funext j; simp [RealNatToComplex, MonomialBetaReal,
      MonomialBeta]
  · funext j; simp [RealNatToComplex, MonomialGammaReal,
      MonomialGamma]

theorem chebyshev_real_parameters :
    RealNatToComplex ChebyshevThetaReal = ChebyshevTheta ∧
    RealNatToComplex ChebyshevBetaReal = ChebyshevBeta ∧
    RealNatToComplex ChebyshevGammaReal = ChebyshevGamma := by
  constructor
  · funext j; cases j <;> simp [RealNatToComplex,
      ChebyshevThetaReal, ChebyshevTheta]
  constructor
  · funext j; simp [RealNatToComplex, ChebyshevBetaReal,
      ChebyshevBeta]
  · funext j; cases j <;> simp [RealNatToComplex,
      ChebyshevGammaReal, ChebyshevGamma]

theorem legendre_real_parameters :
    RealNatToComplex LegendreThetaReal = LegendreTheta ∧
    RealNatToComplex LegendreBetaReal = LegendreBeta ∧
    RealNatToComplex LegendreGammaReal = LegendreGamma := by
  constructor
  · funext j
    simp [RealNatToComplex, LegendreThetaReal,
      LegendreTheta]
  constructor
  · funext j; simp [RealNatToComplex, LegendreBetaReal,
      LegendreBeta]
  · funext j
    simp [RealNatToComplex, LegendreGammaReal,
      LegendreGamma]

theorem hermite_real_parameters :
    RealNatToComplex HermiteThetaReal = HermiteTheta ∧
    RealNatToComplex HermiteBetaReal = HermiteBeta ∧
    RealNatToComplex HermiteGammaReal = HermiteGamma := by
  constructor
  · funext j; simp [RealNatToComplex, HermiteThetaReal,
      HermiteTheta]
  constructor
  · funext j; simp [RealNatToComplex, HermiteBetaReal,
      HermiteBeta]
  · funext j; simp [RealNatToComplex, HermiteGammaReal,
      HermiteGamma]

def VandermondeBound
    (rm : SourceRoundModel) (theta beta gamma : ℕ → ℂ)
    {n : ℕ} (alpha f : Fin (n + 1) → ℂ) : Prop :=
  ∀ i : Fin (n + 1),

    ‖VandermondeFactorizationRounded rm.toScalarRoundModel
          theta beta gamma alpha f i -
        vandermondeFactorizationPrinted theta beta gamma alpha f i‖ ≤
      vandermonde_Coefficient n rm.u *
        ∑ j : Fin (n + 1),
          ‖factorProduct theta beta gamma alpha i j‖ *
            ‖f j‖

/--  for the four named bases in the source: monomial,
Chebyshev, Legendre, and Hermite. -/
theorem named_bases
    (rm : SourceRoundModel) (huround : rm.u < 1)
    {n : ℕ} (alpha : Fin (n + 1) → ℝ)
    (halpha : StrictMono alpha) (halpha0 : ∀ q, 0 ≤ alpha q)
    (f : Fin (n + 1) → ℂ) :
    VandermondeBound rm
        MonomialTheta MonomialBeta MonomialGamma
        (RealFinToComplex alpha) f ∧
    VandermondeBound rm
        ChebyshevTheta ChebyshevBeta ChebyshevGamma
        (RealFinToComplex alpha) f ∧
    VandermondeBound rm
        LegendreTheta LegendreBeta LegendreGamma
        (RealFinToComplex alpha) f ∧
    VandermondeBound rm
        HermiteTheta HermiteBeta HermiteGamma
        (RealFinToComplex alpha) f := by
  rcases monomial_real_parameters with ⟨hmθ, hmβ, hmγ⟩
  rcases chebyshev_real_parameters with ⟨hcθ, hcβ, hcγ⟩
  rcases legendre_real_parameters with ⟨hlθ, hlβ, hlγ⟩
  rcases hermite_real_parameters with ⟨hhθ, hhβ, hhγ⟩
  have hbetaZero : ∀ r (q : Fin (n + 1)),
      r + (q : ℕ) ≤ n - 1 → (0 : ℝ) ≤ alpha q := by
    intro r q _
    exact halpha0 q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have h := vandermondeOf_signs rm huround
      MonomialThetaReal MonomialBetaReal
      MonomialGammaReal alpha halpha
      (by intro r; norm_num [MonomialThetaReal])
      (by intro r; norm_num [MonomialGammaReal])
      (by intro r q hr; simpa [MonomialBetaReal] using
        hbetaZero r q hr) f i
    rw [hmθ, hmβ, hmγ] at h
    exact h
  · intro i
    have h := vandermondeOf_signs rm huround
      ChebyshevThetaReal ChebyshevBetaReal
      ChebyshevGammaReal alpha halpha
      (by intro r; cases r <;> norm_num [ChebyshevThetaReal])
      (by intro r; cases r <;> norm_num [ChebyshevGammaReal])
      (by intro r q hr; simpa [ChebyshevBetaReal] using
        hbetaZero r q hr) f i
    rw [hcθ, hcβ, hcγ] at h
    exact h
  · intro i
    have h := vandermondeOf_signs rm huround
      LegendreThetaReal LegendreBetaReal
      LegendreGammaReal alpha halpha
      (by
        intro r
        unfold LegendreThetaReal
        positivity)
      (by
        intro r
        unfold LegendreGammaReal
        positivity)
      (by intro r q hr; simpa [LegendreBetaReal] using
        hbetaZero r q hr) f i
    rw [hlθ, hlβ, hlγ] at h
    exact h
  · intro i
    have h := vandermondeOf_signs rm huround
      HermiteThetaReal HermiteBetaReal
      HermiteGammaReal alpha halpha
      (by intro r; norm_num [HermiteThetaReal])
      (by intro r; simp [HermiteGammaReal])
      (by intro r q hr; simpa [HermiteBetaReal] using
        hbetaZero r q hr) f i

    rw [hhθ, hhβ, hhγ] at h
    exact h


/-! ### Conditional residual-product kernel -/

/-- The exact (non-asymptotic) coefficient `d(n,u)` in. -/
noncomputable def vandermondeInverseFactorRelativeBudget (n : ℕ) (u : ℝ) : ℝ :=
  (1 + vandermonde_Coefficient n u) ^ n /
      (1 - u) ^ (3 * n) - 1

/-- Relative budgets for the inverse factors in the relation: the first `n`
factors use the proved lower-factor inverse radius `(1-u)^{-3}-1`, while the
last `n` use the explicitly assumed upper-factor radius. -/
noncomputable def InverseFactorRelativeBudget (u : ℝ) (n : ℕ) :
    Fin (n + n) → ℝ :=
  Fin.append (fun _ : Fin n ↦ ((1 - u) ^ 3)⁻¹ - 1)
    (fun _ : Fin n ↦ vandermonde_Coefficient n u)

/-- The scalar product calculation in the relation. -/
theorem inverseFactorRelativeBudget_product
    (u : ℝ) (n : ℕ) (_hu1 : u < 1) :
    scalarSeqProd (n + n)
        (fun r ↦ 1 + InverseFactorRelativeBudget u n r) =
      1 + vandermondeInverseFactorRelativeBudget n u := by
  rw [scalarSeqProd_eq_fin_prod]
  rw [show (∏ r : Fin (n + n),
      (1 + InverseFactorRelativeBudget u n r)) =
      (∏ r : Fin (n + n), Fin.append
        (fun _ : Fin n ↦ ((1 - u) ^ 3)⁻¹)
        (fun _ : Fin n ↦ 1 + vandermonde_Coefficient n u) r) by
    apply Finset.prod_congr rfl
    intro r _hr
    refine Fin.addCases ?_ ?_ r
    · intro i
      rw [InverseFactorRelativeBudget,
        Fin.append_left, Fin.append_left]
      ring
    · intro i
      rw [InverseFactorRelativeBudget,
        Fin.append_right, Fin.append_right]]
  rw [fin_prod_append]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinvpow : ((1 - u) ^ 3)⁻¹ ^ n = ((1 - u) ^ (3 * n))⁻¹ := by
    rw [inv_pow, pow_mul]
  rw [hinvpow]
  simp only [vandermondeInverseFactorRelativeBudget, div_eq_mul_inv]
  ring

/-- 's step. This theorem is deliberately conditional
on local upper-inverse bounds, exactly as the source theorem is conditional on
; the residual product and `d(n,u)` conclusion are derived. -/
theorem inverse_factor_product_bound
    (dim n : ℕ)
    (X deltaX : Fin (n + n) → Fin dim → Fin dim → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1)
    (hdeltaX : ∀ r i j,
      |deltaX r i j| ≤
        InverseFactorRelativeBudget u n r * |X r i j|) :
    ∀ i j,
      |matSeqProd dim (n + n)
          (fun r i j ↦ X r i j + deltaX r i j) i j -
        matSeqProd dim (n + n) X i j| ≤
      vandermondeInverseFactorRelativeBudget n u *
        matSeqProd dim (n + n) (fun r ↦ absMatrix dim (X r)) i j := by
  have hc : 0 ≤ vandermonde_Coefficient n u := by
    unfold vandermonde_Coefficient
    exact sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1 + u))
  have hscale : ∀ r, 0 ≤ InverseFactorRelativeBudget u n r := by
    intro r
    refine Fin.addCases ?_ ?_ r
    · intro k
      rw [InverseFactorRelativeBudget, Fin.append_left]
      apply sub_nonneg.mpr
      rw [one_le_inv₀]
      · exact pow_le_one₀ (by linarith : 0 ≤ 1 - u)
          (by linarith : 1 - u ≤ 1)
      · exact pow_pos (by linarith : 0 < 1 - u) _
    · intro k
      rw [InverseFactorRelativeBudget, Fin.append_right]
      exact hc
  intro i j
  have h := matSeqProd_componentwise_perturbation_bound dim (n + n)
    X deltaX (InverseFactorRelativeBudget u n) hscale hdeltaX i j
  rw [inverseFactorRelativeBudget_product u n hu1] at h
  simpa [vandermondeInverseFactorRelativeBudget] using h

/-! ### Upper-bidiagonal inverse perturbations -/

/-- First identity in the problem, written using the repository's
explicit upper-bidiagonal inverse-entry formula.  The multiplier displays every
diagonal and superdiagonal relative perturbation separately. -/
theorem general_factor
    {N : ℕ} (u e deltaDiag deltaSuper : Fin N → ℝ) (i j : Fin N)
    (hij : (i : ℕ) ≤ j) (hdiag : ∀ p, 1 + deltaDiag p ≠ 0) :
    upperBidiagInvEntry
        (fun p ↦ (1 + deltaDiag p) * u p)
        (fun p ↦ (1 + deltaSuper p) * e p) i j =
      ((∏ p ∈ Finset.univ.filter
          (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j),
          (1 + deltaSuper p) / (1 + deltaDiag p)) /
        (1 + deltaDiag j)) * upperBidiagInvEntry u e i j := by
  simp only [upperBidiagInvEntry, not_lt.mpr hij, if_false]
  have hterm : ∀ p : Fin N,
      -((1 + deltaSuper p) * e p) / ((1 + deltaDiag p) * u p) =
        ((1 + deltaSuper p) / (1 + deltaDiag p)) * (-e p / u p) := by
    intro p
    field_simp [hdiag p]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  field_simp [hdiag j]

/-- Difference form of the first identity. -/
theorem general_difference
    {N : ℕ} (u e deltaDiag deltaSuper : Fin N → ℝ) (i j : Fin N)
    (hij : (i : ℕ) ≤ j) (hdiag : ∀ p, 1 + deltaDiag p ≠ 0) :
    upperBidiagInvEntry
          (fun p ↦ (1 + deltaDiag p) * u p)
          (fun p ↦ (1 + deltaSuper p) * e p) i j -
        upperBidiagInvEntry u e i j =
      (((∏ p ∈ Finset.univ.filter
          (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j),
          (1 + deltaSuper p) / (1 + deltaDiag p)) /
        (1 + deltaDiag j)) - 1) * upperBidiagInvEntry u e i j := by
  rw [general_factor
    u e deltaDiag deltaSuper i j hij hdiag]
  ring

/-- 's structured monomial case:
`Û = diag(1+ε) Ũ`, while each superdiagonal entry of `Ũ` has one
additional factor `1+δ`.  The row factor cancels from every interior ratio. -/
theorem structured_factor
    {N : ℕ} (u e eps delta : Fin N → ℝ) (i j : Fin N)
    (hij : (i : ℕ) ≤ j) (heps : ∀ p, 1 + eps p ≠ 0) :
    upperBidiagInvEntry
        (fun p ↦ (1 + eps p) * u p)
        (fun p ↦ (1 + eps p) * (1 + delta p) * e p) i j =
      ((∏ p ∈ Finset.univ.filter
          (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j), (1 + delta p)) /
        (1 + eps j)) * upperBidiagInvEntry u e i j := by
  simp only [upperBidiagInvEntry, not_lt.mpr hij, if_false]
  have hterm : ∀ p : Fin N,
      -((1 + eps p) * (1 + delta p) * e p) / ((1 + eps p) * u p) =
        (1 + delta p) * (-e p / u p) := by
    intro p
    field_simp [heps p]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  field_simp [heps j]

/-- Difference form of the structured factor identity. -/
theorem structured_difference
    {N : ℕ} (u e eps delta : Fin N → ℝ) (i j : Fin N)
    (hij : (i : ℕ) ≤ j) (heps : ∀ p, 1 + eps p ≠ 0) :
    upperBidiagInvEntry
          (fun p ↦ (1 + eps p) * u p)
          (fun p ↦ (1 + eps p) * (1 + delta p) * e p) i j -
        upperBidiagInvEntry u e i j =
      (((∏ p ∈ Finset.univ.filter
          (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j), (1 + delta p)) /
        (1 + eps j)) - 1) * upperBidiagInvEntry u e i j := by
  rw [structured_factor u e eps delta i j hij heps]
  ring

/-- Mixed signed product lemma needed by. It is proved from the
repository's genuine `prod_error_bound` and `gamma_mul`, rather than assumed as
an inverse-perturbation certificate. -/
theorem mixed_product
    {N : ℕ} (eps delta : Fin N → ℝ) (i j : Fin N) (uround : ℝ)
    (hu0 : 0 ≤ uround)
    (heps : ∀ p, |eps p| ≤ uround)
    (hdelta : ∀ p, |delta p| ≤ uround)
    (hu1 : uround < 1)
    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff uround hu0)
      ((Finset.univ.filter
        (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j)).card + 1)) :
    ∃ η : ℝ,
      |η| ≤ gamma (FPModel.exactWithUnitRoundoff uround hu0)
        ((Finset.univ.filter
          (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j)).card + 1) ∧
      ((∏ p ∈ Finset.univ.filter
          (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j), (1 + delta p)) /
        (1 + eps j)) = 1 + η := by
  let S : Finset (Fin N) := Finset.univ.filter
    (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j)
  let fp := FPModel.exactWithUnitRoundoff uround hu0
  let d : Fin S.card → ℝ := fun k ↦ delta ((S.equivFin).symm k)
  have hvalidS : gammaValid fp S.card :=
    gammaValid_mono fp (Nat.le_succ S.card) (by simpa [fp, S] using hvalid)
  have hd : ∀ k, |d k| ≤ fp.u := by
    intro k
    simpa [d, fp, FPModel.exactWithUnitRoundoff] using
      hdelta (((S.equivFin).symm k).1)
  obtain ⟨θ, hθ, hprod⟩ := prod_error_bound fp S.card d hd hvalidS
  have hprodS : (∏ p ∈ S, (1 + delta p)) = 1 + θ := by
    calc
      (∏ p ∈ S, (1 + delta p)) = ∏ p : S, (1 + delta p.1) := by
        exact (Finset.prod_attach S (fun p ↦ 1 + delta p)).symm
      _ = ∏ k : Fin S.card, (1 + d k) := by
        apply Fintype.prod_equiv S.equivFin
        intro p
        simp [d]
      _ = 1 + θ := hprod
  have hepsj : |eps j| ≤ fp.u := by
    simpa [fp, FPModel.exactWithUnitRoundoff] using heps j
  have hpos : 0 < 1 + eps j := by
    dsimp [fp, FPModel.exactWithUnitRoundoff] at hepsj
    linarith [neg_abs_le (eps j)]
  let α : ℝ := -eps j / (1 + eps j)
  have hαeq : 1 / (1 + eps j) = 1 + α := by
    simp only [α]
    field_simp [hpos.ne']
    ring
  have hα : |α| ≤ gamma fp 1 := by
    simp only [α, abs_div, abs_neg, abs_of_pos hpos]
    have h1u : 0 < 1 - fp.u := by
      dsimp [fp, FPModel.exactWithUnitRoundoff]
      linarith
    have hgamma1 : gamma fp 1 = fp.u / (1 - fp.u) := by
      unfold gamma
      simp
    rw [hgamma1, ← sub_nonneg]
    have key : fp.u / (1 - fp.u) - |eps j| / (1 + eps j) =
        (fp.u * (1 + eps j) - |eps j| * (1 - fp.u)) /
          ((1 - fp.u) * (1 + eps j)) := by
      field_simp [h1u.ne', hpos.ne']
    rw [key]
    apply div_nonneg
    · nlinarith [neg_abs_le (eps j), fp.u_nonneg]
    · exact le_of_lt (mul_pos h1u hpos)
  obtain ⟨η, hη, hηeq⟩ := gamma_mul fp S.card 1 θ α hθ hα
    (by simpa [fp, S] using hvalid)
  refine ⟨η, by simpa [fp, S] using hη, ?_⟩
  change ((∏ p ∈ S, (1 + delta p)) / (1 + eps j)) = 1 + η
  rw [hprodS]
  calc
    (1 + θ) / (1 + eps j) = (1 + θ) * (1 + α) := by
      rw [div_eq_mul_inv]
      congr 1
      simpa [one_div] using hαeq
    _ = 1 + η := hηeq

/-- 's componentwise inverse-entry bound for the actual
row-scaled/superdiagonal perturbation structure. -/
theorem inverse_entry_bound
    {N : ℕ} (u e eps delta : Fin N → ℝ) (i j : Fin N) (uround : ℝ)
    (hu0 : 0 ≤ uround)
    (heps : ∀ p, |eps p| ≤ uround)
    (hdelta : ∀ p, |delta p| ≤ uround)
    (hvalid : gammaValid (FPModel.exactWithUnitRoundoff uround hu0) N) :
    |upperBidiagInvEntry
          (fun p ↦ (1 + eps p) * u p)
          (fun p ↦ (1 + eps p) * (1 + delta p) * e p) i j -
        upperBidiagInvEntry u e i j| ≤
      gamma (FPModel.exactWithUnitRoundoff uround hu0) N *
        |upperBidiagInvEntry u e i j| := by
  let fp := FPModel.exactWithUnitRoundoff uround hu0
  have hu1 : uround < 1 := by
    have hv := hvalid
    unfold gammaValid at hv
    dsimp [FPModel.exactWithUnitRoundoff] at hv
    have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le i) i.isLt
    have hN : (1 : ℝ) ≤ N := by
      exact_mod_cast (Nat.succ_le_iff.mpr hNpos)
    have hu_le : uround ≤ (N : ℝ) * uround := by
      simpa using mul_le_mul_of_nonneg_right hN hu0
    linarith
  have heps_ne : ∀ p, 1 + eps p ≠ 0 := by
    intro p
    have hp : 0 < 1 + eps p := by
      linarith [neg_abs_le (eps p), heps p]
    exact hp.ne'
  by_cases hij : (i : ℕ) ≤ j
  · let S : Finset (Fin N) := Finset.univ.filter
      (fun p : Fin N ↦ (i : ℕ) ≤ p ∧ (p : ℕ) < j)
    have hSsub : S ⊂ (Finset.univ : Finset (Fin N)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro hEq
      have hjmem : j ∈ S := by simp [hEq]
      simp [S] at hjmem
    have hcardlt : S.card < N := by
      simpa using Finset.card_lt_card hSsub
    have hcard : S.card + 1 ≤ N := by omega
    have hvalidS : gammaValid fp (S.card + 1) :=
      gammaValid_mono fp hcard (by simpa [fp] using hvalid)
    obtain ⟨η, hη, hratio⟩ := mixed_product
      eps delta i j uround hu0 heps hdelta hu1
        (by simpa [S, fp] using hvalidS)
    have hdiff := structured_difference
      u e eps delta i j hij heps_ne
    have hfactor :
        upperBidiagInvEntry
              (fun p ↦ (1 + eps p) * u p)
              (fun p ↦ (1 + eps p) * (1 + delta p) * e p) i j -
            upperBidiagInvEntry u e i j =
          η * upperBidiagInvEntry u e i j := by
      rw [hdiff, hratio]
      ring
    rw [hfactor, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact hη.trans (gamma_mono fp hcard (by simpa [fp] using hvalid))
  · have hji : (j : ℕ) < i := Nat.lt_of_not_ge hij
    simp [upperBidiagInvEntry, hji]

/-- The rational coefficient in the conclusion of. -/
noncomputable def vandermondeCoefficient (N : ℕ) (uround : ℝ) : ℝ :=
  (N : ℝ) * uround / (1 - (N : ℝ) * uround)

/-- Source-coefficient form of. -/
theorem source_coefficient
    {N : ℕ} (u e eps delta : Fin N → ℝ) (i j : Fin N) (uround : ℝ)
    (hu0 : 0 ≤ uround)
    (heps : ∀ p, |eps p| ≤ uround)
    (hdelta : ∀ p, |delta p| ≤ uround)
    (hvalid : gammaValid (FPModel.exactWithUnitRoundoff uround hu0) N) :
    |upperBidiagInvEntry
          (fun p ↦ (1 + eps p) * u p)
          (fun p ↦ (1 + eps p) * (1 + delta p) * e p) i j -
        upperBidiagInvEntry u e i j| ≤
      vandermondeCoefficient N uround *
        |upperBidiagInvEntry u e i j| := by
  simpa [vandermondeCoefficient, gamma,
    FPModel.exactWithUnitRoundoff] using
      inverse_entry_bound
        u e eps delta i j uround hu0 heps hdelta hvalid

/-! ## Closure notes

The exact Hermite factorization, the actual rounded factor-product analysis,
the checkerboard specializations, and the conditional residual
chain are producer theorems in this module. remains explicit
as the source's simplifying upper-inverse assumption for general;
it is not replaced by a target-bearing certificate. The abstract
coefficient and the printed `n(n+4)` derivative at zero are recorded below,
but a producer connecting to the actual state-dependent rounded
monomial Stage-II factor sequence is still required for. -/

section SignAndRefinement
/-- Exact scalar model of refinement when the verified residual solve contracts
the error by a fixed factor. -/
noncomputable def RefinementError (q e0 : ℝ) : ℕ → ℝ
  | 0 => e0
  | k + 1 => q * RefinementError q e0 k

theorem refinementError_closed (q e0 : ℝ) (k : ℕ) :
    RefinementError q e0 k = q ^ k * e0 := by
  induction k with
  | zero => simp [RefinementError]
  | succ k ih => rw [RefinementError, ih, pow_succ]; ring

/-- Precise refinement consequence 22.B2: a contraction factor tends the
error to zero. -/
theorem refinement_converges (q e0 : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (RefinementError q e0) atTop (𝓝 0) := by
  have hqabs : |q| < 1 := by simpa [abs_of_nonneg hq0]
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hqabs).mul_const e0
  have heq : RefinementError q e0 = (fun k ↦ q ^ k * e0) := by
    funext k
    exact refinementError_closed q e0 k
  rw [heq]
  simpa using h

end SignAndRefinement

end VandermondeLike


/-- Reverse a finite matrix sequence without changing its entries. -/
noncomputable def ReverseMatrixSeq {d : ℕ} :
    (m : ℕ) → (Fin m → Matrix (Fin d) (Fin d) ℂ) →
      Fin m → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => Fin.elim0
  | m + 1, X => Fin.cons (X (Fin.last m))
      (ReverseMatrixSeq m (fun r => X r.castSucc))

noncomputable def ReverseInverseMatrixSeq {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Fin m → Matrix (Fin d) (Fin d) ℂ :=
  fun r => (ReverseMatrixSeq m X r)⁻¹

theorem reverseMatrixSeq_snoc {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ReverseMatrixSeq (m + 1) (Fin.snoc X A) =
      Fin.cons A (ReverseMatrixSeq m X) := by
  funext r
  refine Fin.cases ?_ (fun q => ?_) r
  · simp [ReverseMatrixSeq]
  · simp [ReverseMatrixSeq]

theorem reverseInverseMatrixSeq_snoc {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ReverseInverseMatrixSeq (Fin.snoc X A) =
      Fin.cons A⁻¹ (ReverseInverseMatrixSeq X) := by
  funext r
  rw [ReverseInverseMatrixSeq,
    reverseMatrixSeq_snoc]
  refine Fin.cases ?_ (fun q => ?_) r
  · simp
  · rfl

/-- 's algebraic factor reversal: the inverse of a finite
product is the product of the factor inverses in reverse order. -/
theorem reverse_inverse_product {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ComplexMatSeqProd d m (ReverseInverseMatrixSeq X) =
      (ComplexMatSeqProd d m X)⁻¹ := by
  induction m with
  | zero => simp [ComplexMatSeqProd]
  | succ m ih =>
      let X0 : Fin m → Matrix (Fin d) (Fin d) ℂ := fun r => X r.castSucc
      let A : Matrix (Fin d) (Fin d) ℂ := X (Fin.last m)
      have hX : X = Fin.snoc X0 A := by
        funext r
        refine Fin.lastCases ?_ (fun q => ?_) r
        · simp [A]
        · simp [X0]
      rw [hX, ComplexMatSeqProd_snoc, Matrix.mul_inv_rev]
      rw [reverseInverseMatrixSeq_snoc]
      rw [ComplexMatSeqProd_cons, ih]

noncomputable def VandermondeFactorizationExactInverseFactorSeq
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) :

    Fin (n + n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Fin.append
    (ReverseInverseMatrixSeq
      (ExactStageILowerFactorSeq alpha n))
    (ReverseInverseMatrixSeq
      (ExactStageIIUpperFactorSeq theta beta gamma alpha n))

noncomputable def RoundedInverseFactorSeq
    (rm : SourceRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    Fin (n + n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let c := RoundedStageIFin
    rm.toScalarRoundModel alpha f n
  Fin.append
    (ReverseInverseMatrixSeq
      (RoundedStageILowerFactorSeq rm alpha f n))
    (ReverseInverseMatrixSeq
      (RoundedStageIIUpperFactorSeq rm.toScalarRoundModel
        theta beta gamma alpha n c))

noncomputable def RoundedInverseFactorDelta
    (rm : SourceRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    Fin (n + n) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun r => RoundedInverseFactorSeq
      rm theta beta gamma alpha f r -
    VandermondeFactorizationExactInverseFactorSeq theta beta gamma alpha r

theorem exact_inverse_factor_product
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) :
    ComplexMatSeqProd (n + 1) (n + n)
        (VandermondeFactorizationExactInverseFactorSeq
          theta beta gamma alpha) =
      (factorProduct theta beta gamma alpha)⁻¹ := by
  rw [VandermondeFactorizationExactInverseFactorSeq,
    ComplexMatSeqProd_append,
    reverse_inverse_product,
    reverse_inverse_product,
    exactStageILowerFactorSeq_product,
    exactStageIIUpperFactorSeq_product,
    factorProduct, Matrix.mul_inv_rev]

theorem rounded_inverse_factor_product
    (rm : SourceRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) :
    ComplexMatSeqProd (n + 1) (n + n)
        (RoundedInverseFactorSeq
          rm theta beta gamma alpha f) =
      (ComplexMatSeqProd (n + 1) (n + n)
      (RoundedFactorSeq
          rm theta beta gamma alpha f))⁻¹ := by
  let c := RoundedStageIFin
    rm.toScalarRoundModel alpha f n
  rw [RoundedInverseFactorSeq,
    ComplexMatSeqProd_append,
    reverse_inverse_product,

    reverse_inverse_product,
    RoundedFactorSeq,
    ComplexMatSeqProd_append, Matrix.mul_inv_rev]

/-- The source's sole simplifying assumption, stated exactly on the
actual rounded upper-factor inverses.  Reversal places those `n` factors in
the last half of the inverse-factor sequence. -/
def RoundedUpperFactorInverseBudget
    (rm : SourceRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (c : ℝ) : Prop :=
  let a := RoundedStageIFin
    rm.toScalarRoundModel alpha f n
  (∀ q : Fin n, IsUnit
      (RoundedStageIIUpperFactorSeq rm.toScalarRoundModel
        theta beta gamma alpha n a q).det) ∧
    ∀ q : Fin n, ∀ i j,
      ‖(RoundedStageIIUpperFactorSeq rm.toScalarRoundModel
            theta beta gamma alpha n a q)⁻¹ i j -
          (ExactStageIIUpperFactorSeq theta beta gamma alpha n q)⁻¹ i j‖ ≤
        c * ‖(ExactStageIIUpperFactorSeq
          theta beta gamma alpha n q)⁻¹ i j‖

noncomputable def InverseFactorRelativeBudgetWith
    (u c : ℝ) (n : ℕ) : Fin (n + n) → ℝ :=
  Fin.append (fun _ : Fin n => ((1 - u) ^ 3)⁻¹ - 1)
    (fun _ : Fin n => c)

noncomputable def coefficientWith
    (n : ℕ) (u c : ℝ) : ℝ :=
  (1 + c) ^ n / (1 - u) ^ (3 * n) - 1

theorem inverseFactorRelativeBudgetWith_product
    (u c : ℝ) (n : ℕ) (_hu1 : u < 1) :
    scalarSeqProd (n + n)
        (fun r => 1 + InverseFactorRelativeBudgetWith u c n r) =
      1 + coefficientWith n u c := by
  rw [scalarSeqProd_eq_fin_prod]
  rw [show (∏ r : Fin (n + n),
      (1 + InverseFactorRelativeBudgetWith u c n r)) =
      (∏ r : Fin (n + n), Fin.append
        (fun _ : Fin n => ((1 - u) ^ 3)⁻¹)
        (fun _ : Fin n => 1 + c) r) by
    apply Finset.prod_congr rfl
    intro r _hr
    refine Fin.addCases ?_ ?_ r
    · intro i
      rw [InverseFactorRelativeBudgetWith,
        Fin.append_left, Fin.append_left]
      ring
    · intro i
      rw [InverseFactorRelativeBudgetWith,
        Fin.append_right, Fin.append_right]]
  rw [fin_prod_append]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinvpow : ((1 - u) ^ 3)⁻¹ ^ n = ((1 - u) ^ (3 * n))⁻¹ := by
    rw [inv_pow, pow_mul]
  rw [hinvpow]
  simp only [coefficientWith, div_eq_mul_inv]
  ring


noncomputable def InverseLocalError (δ : ℂ) : ℂ :=
  -δ / (1 + δ)

theorem one_add_inverseLocalError {δ : ℂ}
    (hδ : 1 + δ ≠ 0) :
    1 + InverseLocalError δ = (1 + δ)⁻¹ := by
  unfold InverseLocalError
  field_simp [hδ]
  ring

theorem inverseLocalError_norm_le
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) {δ : ℂ}
    (hδ : ‖δ‖ ≤ u) :
    ‖InverseLocalError δ‖ ≤ u / (1 - u) := by
  have hδlt : ‖δ‖ < 1 := hδ.trans_lt hu1
  have hne : 1 + δ ≠ 0 := one_add_ne_zero_of_norm_lt_one hδlt
  have hdenpos : 0 < ‖1 + δ‖ := norm_pos_iff.mpr hne
  have hdenlower : 1 - u ≤ ‖1 + δ‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + δ‖ + ‖δ‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
        _ = ‖(1 + δ) - δ‖ := by ring
        _ ≤ ‖1 + δ‖ + ‖δ‖ := norm_sub_le _ _
    linarith
  have hqnonneg : 0 ≤ u / (1 - u) := div_nonneg hu (by linarith)
  have hqident : (u / (1 - u)) * (1 - u) = u := by
    field_simp [ne_of_gt (by linarith : 0 < 1 - u)]
  have hmul : u ≤ (u / (1 - u)) * ‖1 + δ‖ := by
    calc
      u = (u / (1 - u)) * (1 - u) := hqident.symm
      _ ≤ (u / (1 - u)) * ‖1 + δ‖ :=
        mul_le_mul_of_nonneg_left hdenlower hqnonneg
  unfold InverseLocalError
  rw [norm_div, norm_neg]
  exact (div_le_iff₀ hdenpos).2 (hδ.trans (by simpa [mul_comm] using hmul))

theorem complexErrorProd_inverse_eq
    (m : ℕ) (δ : Fin m → ℂ) (hne : ∀ i, 1 + δ i ≠ 0) :
    ComplexErrorProd m (fun i => InverseLocalError (δ i)) =
      (ComplexErrorProd m δ)⁻¹ := by
  induction m with
  | zero => simp [ComplexErrorProd]
  | succ m ih =>
      rw [ComplexErrorProd, ComplexErrorProd,
        one_add_inverseLocalError (hne 0),
        ih (fun i => δ i.succ) (fun i => hne i.succ)]
      rw [mul_inv_rev]
      ring

theorem complexErrorProd_inverse_sub_one_norm_le
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1)
    (m : ℕ) (δ : Fin m → ℂ) (hδ : ∀ i, ‖δ i‖ ≤ u) :
    ‖(ComplexErrorProd m δ)⁻¹ - 1‖ ≤
      ((1 - u) ^ m)⁻¹ - 1 := by
  let q := u / (1 - u)
  have hq : 0 ≤ q := div_nonneg hu (by linarith)
  have hne : ∀ i, 1 + δ i ≠ 0 := fun i =>
    one_add_ne_zero_of_norm_lt_one ((hδ i).trans_lt hu1)
  have heps : ∀ i, ‖InverseLocalError (δ i)‖ ≤ q := fun i =>

    inverseLocalError_norm_le u hu hu1 (hδ i)
  have h := ComplexErrorProd_sub_one_norm_le q hq m
    (fun i => InverseLocalError (δ i)) heps
  rw [complexErrorProd_inverse_eq m δ hne] at h
  have hone : 1 + q = (1 - u)⁻¹ := by
    dsimp [q]
    field_simp [ne_of_gt (by linarith : 0 < 1 - u)]
    ring
  rw [hone, inv_pow] at h
  exact h

theorem stageIRowMultiplier_inv_sub_one_norm_le {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha c : Fin N → ℂ) (k : ℕ) (i : Fin N) :
    ‖(StageIRowMultiplier rm alpha c k i)⁻¹ - 1‖ ≤
      ((1 - rm.u) ^ 3)⁻¹ - 1 := by
  let base := rm.toScalarRoundModel
  let a := finExtend alpha
  let x := finExtend c
  let saved := StageILastSaved a k ((i : ℕ) - 1)
  by_cases hik : (i : ℕ) ≤ k
  · have hpos : 0 < (1 - rm.u) ^ 3 := pow_pos (by linarith) _
    have hbase0 : 0 ≤ 1 - rm.u := by linarith
    have hbase1 : 1 - rm.u ≤ 1 := by linarith [rm.u_nonneg]
    have hle : (1 - rm.u) ^ 3 ≤ 1 :=
      pow_le_one₀ hbase0 hbase1
    have hone : 1 ≤ ((1 - rm.u) ^ 3)⁻¹ :=
      (one_le_inv₀ hpos).2 hle
    simpa [StageIRowMultiplier, hik] using sub_nonneg.mpr hone
  · by_cases heq : a i = a ((i : ℕ) - k - 1)
    · let δ := base.divError (x i) (k + 1 : ℂ)
      let eps : Fin 3 → ℂ := ![δ, 0, 0]
      have heps : ∀ r, ‖eps r‖ ≤ rm.u := by
        intro r
        fin_cases r
        · exact base.divError_bound _ _
        · simpa [eps] using rm.u_nonneg
        · simpa [eps] using rm.u_nonneg
      have h := complexErrorProd_inverse_sub_one_norm_le
        rm.u rm.u_nonneg huround 3 eps heps
      simpa [StageIRowMultiplier, hik, heq, base, a, x,
        δ, eps, ComplexErrorProd] using h
    · let δ0 := base.subError (x i) (x saved)
      let δ1 := rm.subDivError (a i) (a ((i : ℕ) - k - 1))
      let δ2 := base.divError
        (base.flSub (x i) (x saved))
        (base.flSub (a i) (a ((i : ℕ) - k - 1)))
      let eps : Fin 3 → ℂ := ![δ0, δ1, δ2]
      have heps : ∀ r, ‖eps r‖ ≤ rm.u := by
        intro r
        fin_cases r
        · exact base.subError_bound _ _
        · exact rm.subDivError_bound _ _
        · exact base.divError_bound _ _
      have h := complexErrorProd_inverse_sub_one_norm_le
        rm.u rm.u_nonneg huround 3 eps heps
      have heq' : alpha i ≠
          finExtend alpha ((i : ℕ) - k - 1) := by
        simpa [a] using heq
      simpa [StageIRowMultiplier, hik, heq, base, a, x, saved,

        heq', δ0, δ1, δ2, eps, ComplexErrorProd, mul_assoc] using h

theorem stageIRowMultiplier_ne_zero {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha c : Fin N → ℂ) (k : ℕ) (i : Fin N) :
    StageIRowMultiplier rm alpha c k i ≠ 0 := by
  let base := rm.toScalarRoundModel
  let a := finExtend alpha
  let x := finExtend c
  let saved := StageILastSaved a k ((i : ℕ) - 1)
  by_cases hik : (i : ℕ) ≤ k
  · simp [StageIRowMultiplier, hik]
  · by_cases heq : a i = a ((i : ℕ) - k - 1)
    · simp only [StageIRowMultiplier, hik, if_false, heq, if_true,
        a]
      exact one_add_ne_zero_of_norm_lt_one
        ((base.divError_bound _ _).trans_lt huround)
    · simp only [StageIRowMultiplier, hik, if_false, heq,
        a]
      exact mul_ne_zero
        (mul_ne_zero
          (one_add_ne_zero_of_norm_lt_one
            ((base.subError_bound _ _).trans_lt huround))
          (one_add_ne_zero_of_norm_lt_one
            ((rm.subDivError_bound _ _).trans_lt huround)))
        (one_add_ne_zero_of_norm_lt_one
          ((base.divError_bound _ _).trans_lt huround))

noncomputable def StageIRowDiagonal {N : ℕ}
    (rm : SourceRoundModel) (alpha c : Fin N → ℂ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (StageIRowMultiplier rm alpha c k)

theorem roundedStageILowerFactor_eq_diagonal_mul {N : ℕ}
    (rm : SourceRoundModel) (alpha c : Fin N → ℂ) (k : ℕ) :
    RoundedStageILowerFactor rm alpha c k =
      StageIRowDiagonal rm alpha c k *
        StageILowerFactor alpha k := by
  ext i j
  simp [RoundedStageILowerFactor, StageIRowDiagonal,
    Matrix.diagonal_mul]

theorem roundedStageILowerFactor_inverse_bound {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha c : Fin N → ℂ) (k : ℕ) :
    ∀ i j,
      ‖(RoundedStageILowerFactor rm alpha c k)⁻¹ i j -
          (StageILowerFactor alpha k)⁻¹ i j‖ ≤
        (((1 - rm.u) ^ 3)⁻¹ - 1) *
          ‖(StageILowerFactor alpha k)⁻¹ i j‖ := by
  intro i j
  rw [roundedStageILowerFactor_eq_diagonal_mul,
    Matrix.mul_inv_rev, StageIRowDiagonal, Matrix.inv_diagonal,
    Matrix.mul_diagonal]
  have hdunit : IsUnit (StageIRowMultiplier rm alpha c k) := by
    rw [Pi.isUnit_iff]
    intro q
    exact (isUnit_iff_ne_zero.mpr
      (stageIRowMultiplier_ne_zero rm huround alpha c k q))
  rcases hdunit with ⟨du, hdu⟩

  have hinvApply :
      Ring.inverse (StageIRowMultiplier rm alpha c k) j =
        (StageIRowMultiplier rm alpha c k j)⁻¹ := by
    rw [← hdu, Ring.inverse_unit]
    have hmul :
        (↑du : Fin N → ℂ) j * (↑(du⁻¹) : Fin N → ℂ) j = 1 := by
      exact congrFun du.val_inv j
    have hduj : (↑du : Fin N → ℂ) j ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hmul
      exact zero_ne_one hmul
    exact ((mul_eq_one_iff_inv_eq₀ hduj).mp hmul).symm
  rw [hinvApply]
  change ‖(StageILowerFactor alpha k)⁻¹ i j *
        (StageIRowMultiplier rm alpha c k j)⁻¹ -
      (StageILowerFactor alpha k)⁻¹ i j‖ ≤ _
  rw [show (StageILowerFactor alpha k)⁻¹ i j *
          (StageIRowMultiplier rm alpha c k j)⁻¹ -
        (StageILowerFactor alpha k)⁻¹ i j =
      (StageILowerFactor alpha k)⁻¹ i j *
        ((StageIRowMultiplier rm alpha c k j)⁻¹ - 1) by ring,
    norm_mul]
  have h := mul_le_mul_of_nonneg_left
    (stageIRowMultiplier_inv_sub_one_norm_le
      rm huround alpha c k j)
    (norm_nonneg ((StageILowerFactor alpha k)⁻¹ i j))
  simpa [mul_comm] using h

theorem reverseInverseMatrixSeq_bound {d m : ℕ}
    (X Y : Fin m → Matrix (Fin d) (Fin d) ℂ) (ρ : ℝ)
    (h : ∀ q i j, ‖(Y q)⁻¹ i j - (X q)⁻¹ i j‖ ≤
      ρ * ‖(X q)⁻¹ i j‖) :
    ∀ q i j,
      ‖ReverseInverseMatrixSeq Y q i j -
          ReverseInverseMatrixSeq X q i j‖ ≤
        ρ * ‖ReverseInverseMatrixSeq X q i j‖ := by
  induction m with
  | zero =>
      intro q
      exact Fin.elim0 q
  | succ m ih =>
      let X0 : Fin m → Matrix (Fin d) (Fin d) ℂ := fun q => X q.castSucc
      let Y0 : Fin m → Matrix (Fin d) (Fin d) ℂ := fun q => Y q.castSucc
      let XA : Matrix (Fin d) (Fin d) ℂ := X (Fin.last m)
      let YA : Matrix (Fin d) (Fin d) ℂ := Y (Fin.last m)
      have hX : X = Fin.snoc X0 XA := by
        funext q
        refine Fin.lastCases ?_ (fun r => ?_) q
        · simp [XA]
        · simp [X0]
      have hY : Y = Fin.snoc Y0 YA := by
        funext q
        refine Fin.lastCases ?_ (fun r => ?_) q
        · simp [YA]
        · simp [Y0]
      rw [hX, hY, reverseInverseMatrixSeq_snoc,
        reverseInverseMatrixSeq_snoc]
      intro q
      refine Fin.cases ?_ (fun r => ?_) q
      · intro i j

        simpa [XA, YA] using h (Fin.last m) i j
      · intro i j
        apply ih X0 Y0
        intro r i j
        simpa [X0, Y0] using h r.castSucc i j

theorem roundedStageILowerFactorSeq_inverse_bound {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha f : Fin N → ℂ) (s : ℕ) :
    ∀ r i j,
      ‖(RoundedStageILowerFactorSeq rm alpha f s r)⁻¹ i j -
          (ExactStageILowerFactorSeq alpha s r)⁻¹ i j‖ ≤
        (((1 - rm.u) ^ 3)⁻¹ - 1) *
          ‖(ExactStageILowerFactorSeq alpha s r)⁻¹ i j‖ := by
  induction s with
  | zero =>
      intro r
      exact Fin.elim0 r
  | succ k ih =>
      intro r
      refine Fin.cases ?_ (fun q => ?_) r
      · intro i j
        simpa [RoundedStageILowerFactorSeq,
          ExactStageILowerFactorSeq] using
          roundedStageILowerFactor_inverse_bound rm huround alpha
            (RoundedStageIFin
              rm.toScalarRoundModel alpha f k) k i j
      · intro i j
        simpa [RoundedStageILowerFactorSeq,
          ExactStageILowerFactorSeq] using ih q i j

theorem reversedStageILowerFactorSeq_inverse_bound {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha f : Fin N → ℂ) (s : ℕ) :
    ∀ r i j,
      ‖ReverseInverseMatrixSeq
            (RoundedStageILowerFactorSeq rm alpha f s) r i j -
          ReverseInverseMatrixSeq
            (ExactStageILowerFactorSeq alpha s) r i j‖ ≤
        (((1 - rm.u) ^ 3)⁻¹ - 1) *
          ‖ReverseInverseMatrixSeq
            (ExactStageILowerFactorSeq alpha s) r i j‖ :=
  reverseInverseMatrixSeq_bound _ _ _
    (roundedStageILowerFactorSeq_inverse_bound
      rm huround alpha f s)

theorem reversedStageIIUpperFactorSeq_inverse_bound
    (rm : SourceRoundModel)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (c : ℝ)
    (h22_24 : RoundedUpperFactorInverseBudget rm theta beta gamma alpha f c) :
    let a := RoundedStageIFin
      rm.toScalarRoundModel alpha f n
    ∀ r i j,
      ‖ReverseInverseMatrixSeq
            (RoundedStageIIUpperFactorSeq
              rm.toScalarRoundModel theta beta gamma alpha n a) r i j -
          ReverseInverseMatrixSeq
            (ExactStageIIUpperFactorSeq
              theta beta gamma alpha n) r i j‖ ≤

        c * ‖ReverseInverseMatrixSeq
          (ExactStageIIUpperFactorSeq
            theta beta gamma alpha n) r i j‖ := by
  dsimp only
  apply reverseInverseMatrixSeq_bound
  exact h22_24.2

theorem actual_inverse_factor_delta_bound
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (c : ℝ)
    (h22_24 : RoundedUpperFactorInverseBudget rm theta beta gamma alpha f c) :
    ∀ r i j,
      ‖RoundedInverseFactorDelta
          rm theta beta gamma alpha f r i j‖ ≤
        InverseFactorRelativeBudgetWith rm.u c n r *
          ‖VandermondeFactorizationExactInverseFactorSeq
            theta beta gamma alpha r i j‖ := by
  intro r
  refine Fin.addCases ?_ ?_ r
  · intro q i j
    simpa [RoundedInverseFactorDelta,
      RoundedInverseFactorSeq,
      VandermondeFactorizationExactInverseFactorSeq,
      InverseFactorRelativeBudgetWith, Fin.append_right] using
      reversedStageILowerFactorSeq_inverse_bound
        rm huround alpha f n q i j
  · intro q i j
    unfold RoundedInverseFactorDelta
    dsimp only [RoundedInverseFactorSeq,
      VandermondeFactorizationExactInverseFactorSeq,
      InverseFactorRelativeBudgetWith]
    simp only [Fin.append_right]
    exact
      reversedStageIIUpperFactorSeq_inverse_bound
        rm theta beta gamma alpha f c h22_24 q i j

theorem actual_inverse_factor_product_bound
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h22_24 : RoundedUpperFactorInverseBudget rm theta beta gamma alpha f c) :
    ∀ i j,
      ‖ComplexMatSeqProd (n + 1) (n + n)
            (RoundedInverseFactorSeq
              rm theta beta gamma alpha f) i j -
          ComplexMatSeqProd (n + 1) (n + n)
            (VandermondeFactorizationExactInverseFactorSeq
              theta beta gamma alpha) i j‖ ≤
        coefficientWith n rm.u c *
          matSeqProd (n + 1) (n + n)
            (fun r => NormMatrix
              (VandermondeFactorizationExactInverseFactorSeq
                theta beta gamma alpha r)) i j := by
  have hscale : ∀ r,
      0 ≤ InverseFactorRelativeBudgetWith rm.u c n r := by
    intro r
    refine Fin.addCases ?_ ?_ r
    · intro q
      rw [InverseFactorRelativeBudgetWith, Fin.append_left]

      apply sub_nonneg.mpr
      rw [one_le_inv₀]
      · exact pow_le_one₀ (by linarith [rm.u_nonneg])
          (by linarith [rm.u_nonneg])
      · exact pow_pos (by linarith : 0 < 1 - rm.u) _
    · intro q
      rw [InverseFactorRelativeBudgetWith, Fin.append_right]
      exact hc
  have hseq :
      (fun r =>
          VandermondeFactorizationExactInverseFactorSeq
              theta beta gamma alpha r +
            RoundedInverseFactorDelta
              rm theta beta gamma alpha f r) =
        RoundedInverseFactorSeq
          rm theta beta gamma alpha f := by
    funext r
    ext i j
    simp [RoundedInverseFactorDelta]
  intro i j
  have h := ComplexMatSeqProd_componentwise_perturbation_bound
    (n + 1) (n + n)
    (VandermondeFactorizationExactInverseFactorSeq
      theta beta gamma alpha)
    (RoundedInverseFactorDelta
      rm theta beta gamma alpha f)
    (InverseFactorRelativeBudgetWith rm.u c n)
    hscale
    (actual_inverse_factor_delta_bound
      rm huround theta beta gamma alpha f c h22_24) i j
  rw [hseq,
    inverseFactorRelativeBudgetWith_product
      rm.u c n huround] at h
  simpa using h

/--  in the inverse-matrix form displayed. -/
theorem actual_inverse_matrix_bound
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h22_24 : RoundedUpperFactorInverseBudget rm theta beta gamma alpha f c) :
    ∀ i j,
      ‖(ComplexMatSeqProd (n + 1) (n + n)
            (RoundedFactorSeq
              rm theta beta gamma alpha f))⁻¹ i j -
          (factorProduct
            theta beta gamma alpha)⁻¹ i j‖ ≤
        coefficientWith n rm.u c *
          matSeqProd (n + 1) (n + n)
            (fun r => NormMatrix
              (VandermondeFactorizationExactInverseFactorSeq
                theta beta gamma alpha r)) i j := by
  intro i j
  rw [← rounded_inverse_factor_product,
    ← exact_inverse_factor_product]
  exact actual_inverse_factor_product_bound
    rm huround theta beta gamma alpha f c hc h22_24 i j

theorem ComplexMatSeqProd_det_isUnit {d m : ℕ}
    (X : Fin m → Matrix (Fin d) (Fin d) ℂ)

    (hX : ∀ q, IsUnit (X q).det) :
    IsUnit (ComplexMatSeqProd d m X).det := by
  induction m with
  | zero =>
      simp [ComplexMatSeqProd]
  | succ m ih =>
      rw [ComplexMatSeqProd, Matrix.det_mul]
      exact (hX 0).mul
        (ih (fun q => X q.succ) (fun q => hX q.succ))

theorem stageILowerFactor_diagonal_ne_zero {N : ℕ}
    (alpha : Fin N → ℂ) (k : ℕ) (i : Fin N) :
    StageILowerFactor alpha k i i ≠ 0 := by
  rw [StageILowerFactor, LinearMap.toMatrix'_apply]
  change stageIStep
      (finExtend alpha)
      (finExtend (Pi.single i 1)) k i ≠ 0
  by_cases hik : (i : ℕ) ≤ k
  · simp [stageIStep, hik]
  · by_cases heq : finExtend alpha i =
        finExtend alpha ((i : ℕ) - k - 1)
    · simp [stageIStep, hik, heq]
      exact_mod_cast Nat.succ_ne_zero k
    · have hsave :
          StageILastSaved (finExtend alpha) k
              ((i : ℕ) - 1) < (i : ℕ) := by
        have hle := StageILastSaved_le
          (finExtend alpha) k ((i : ℕ) - 1) (by omega)
        omega
      have hsne :
          StageILastSaved (finExtend alpha) k
              ((i : ℕ) - 1) ≠ (i : ℕ) := ne_of_lt hsave
      have heq' : alpha i ≠
          finExtend alpha ((i : ℕ) - k - 1) := by
        simpa using heq
      simp [stageIStep, hik,
        heq', FinExtend_single, hsne]
      exact sub_ne_zero.mpr heq'

theorem stageILowerFactor_det_isUnit {N : ℕ}
    (alpha : Fin N → ℂ) (k : ℕ) :
    IsUnit (StageILowerFactor alpha k).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_of_lowerTriangular _
    (stageILowerFactor_lowerTriangular alpha k)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    stageILowerFactor_diagonal_ne_zero alpha k i

theorem stageIRowDiagonal_det_isUnit {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha c : Fin N → ℂ) (k : ℕ) :
    IsUnit (StageIRowDiagonal rm alpha c k).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [StageIRowDiagonal, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    stageIRowMultiplier_ne_zero rm huround alpha c k i

theorem roundedStageILowerFactor_det_isUnit {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha c : Fin N → ℂ) (k : ℕ) :

    IsUnit (RoundedStageILowerFactor rm alpha c k).det := by
  rw [roundedStageILowerFactor_eq_diagonal_mul,
    Matrix.det_mul]
  exact (stageIRowDiagonal_det_isUnit
    rm huround alpha c k).mul
      (stageILowerFactor_det_isUnit alpha k)

theorem roundedStageILowerFactorSeq_det_isUnit {N : ℕ}
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (alpha f : Fin N → ℂ) (s : ℕ) :
    ∀ q, IsUnit
      (RoundedStageILowerFactorSeq rm alpha f s q).det := by
  induction s with
  | zero =>
      intro q
      exact Fin.elim0 q
  | succ k ih =>
      intro q
      refine Fin.cases ?_ (fun r => ?_) q
      · simpa [RoundedStageILowerFactorSeq] using
          roundedStageILowerFactor_det_isUnit rm huround alpha
            (RoundedStageIFin
              rm.toScalarRoundModel alpha f k) k
      · simpa [RoundedStageILowerFactorSeq] using ih r

theorem roundedFactorProduct_det_isUnit
    (rm : SourceRoundModel) (huround : rm.u < 1)
    (theta beta gamma : ℕ → ℂ) {n : ℕ}
    (alpha f : Fin (n + 1) → ℂ) (c : ℝ)
    (h22_24 : RoundedUpperFactorInverseBudget rm theta beta gamma alpha f c) :
    IsUnit (ComplexMatSeqProd (n + 1) (n + n)
      (RoundedFactorSeq
        rm theta beta gamma alpha f)).det := by
  apply ComplexMatSeqProd_det_isUnit
  intro r
  refine Fin.addCases ?_ ?_ r
  · intro q
    simpa [RoundedFactorSeq] using h22_24.1 q
  · intro q
    unfold RoundedFactorSeq
    simp only [Fin.append_right]
    exact roundedStageILowerFactorSeq_det_isUnit
      rm huround alpha f n q

/-- the residual of the actual rounded
output, obtained from the actual inverse-factor product estimate. -/
theorem actual_residual_bound
    (rm : SourceRoundModel) (huround : rm.u < 1)
    {theta beta gamma : ℕ → ℂ} {p : ℕ → Polynomial ℂ}
    (hp : ThreeTermRecurrence theta beta gamma p)
    (htheta : ∀ j, theta j ≠ 0) {n : ℕ}
    (alpha : Fin (n + 1) → ℂ) (hcontig : ContiguousNodes alpha)
    (f : Fin (n + 1) → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h22_24 : RoundedUpperFactorInverseBudget rm theta beta gamma alpha f c) :
    ∀ i,
      ‖f i -
          (HermiteConfluentVandermondeLike
            (fun q : Fin (n + 1) => p q) alpha).transpose.mulVec
            (VandermondeFactorizationRounded rm.toScalarRoundModel
              theta beta gamma alpha f) i‖ ≤

        coefficientWith n rm.u c *
          ∑ j : Fin (n + 1),
            matSeqProd (n + 1) (n + n)
                (fun r => NormMatrix
                  (VandermondeFactorizationExactInverseFactorSeq
                    theta beta gamma alpha r)) i j *
              ‖VandermondeFactorizationRounded rm.toScalarRoundModel
                theta beta gamma alpha f j‖ := by
  let W := ComplexMatSeqProd (n + 1) (n + n)
    (RoundedFactorSeq
      rm theta beta gamma alpha f)
  let A := factorProduct theta beta gamma alpha
  let P := (HermiteConfluentVandermondeLike
    (fun q : Fin (n + 1) => p q) alpha).transpose
  let xhat := VandermondeFactorizationRounded rm.toScalarRoundModel
    theta beta gamma alpha f
  have hWunit : IsUnit W.det := by
    exact roundedFactorProduct_det_isUnit
      rm huround theta beta gamma alpha f c h22_24
  have hWx : W.mulVec f = xhat := by
    exact actual_rounded_factor_product
      rm huround theta beta gamma alpha f
  have hWinvx : W⁻¹.mulVec xhat = f := by
    rw [← hWx, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul W hWunit, Matrix.one_mulVec]
  have hAinv : A⁻¹ = P := by
    exact Matrix.inv_eq_right_inv
      (hermite_product_mul_confluentTranspose
        hp htheta alpha hcontig)
  intro i
  change ‖f i - P.mulVec xhat i‖ ≤ _
  have hres : f i - P.mulVec xhat i =
      (W⁻¹ - A⁻¹).mulVec xhat i := by
    rw [← hWinvx, hAinv]
    simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
  rw [hres, Matrix.mulVec]
  calc
    ‖∑ j : Fin (n + 1), (W⁻¹ - A⁻¹) i j * xhat j‖
        ≤ ∑ j : Fin (n + 1), ‖(W⁻¹ - A⁻¹) i j * xhat j‖ :=
      norm_sum_le _ _
    _ = ∑ j : Fin (n + 1),
          ‖(W⁻¹ - A⁻¹) i j‖ * ‖xhat j‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul]
    _ ≤ ∑ j : Fin (n + 1),
          (coefficientWith n rm.u c *
            matSeqProd (n + 1) (n + n)
              (fun r => NormMatrix
                (VandermondeFactorizationExactInverseFactorSeq
                  theta beta gamma alpha r)) i j) * ‖xhat j‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right
      · exact actual_inverse_matrix_bound
          rm huround theta beta gamma alpha f c hc h22_24 i j
      · exact norm_nonneg _
    _ = coefficientWith n rm.u c *
          ∑ j : Fin (n + 1),
            matSeqProd (n + 1) (n + n)

                (fun r => NormMatrix
                  (VandermondeFactorizationExactInverseFactorSeq
                    theta beta gamma alpha r)) i j * ‖xhat j‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring



noncomputable def upperInverseCoefficient
    (n : ℕ) (u : ℝ) : ℝ :=
  vandermondeCoefficient (n + 1) u

noncomputable def chebyshevNodeExtremaCoefficient
    (n : ℕ) (u : ℝ) : ℝ :=
  coefficientWith n u
    (upperInverseCoefficient n u)

theorem coefficient_explicit
    (n : ℕ) (u : ℝ)
    (hnu : 1 - ((n + 1 : ℕ) : ℝ) * u ≠ 0) :
    chebyshevNodeExtremaCoefficient n u =
      (1 - ((n + 1 : ℕ) : ℝ) * u)⁻¹ ^ n /
          (1 - u) ^ (3 * n) - 1 := by
  unfold chebyshevNodeExtremaCoefficient
    upperInverseCoefficient
    coefficientWith
    vandermondeCoefficient
  congr 2
  field_simp [hnu]
  ring

theorem first_order (n : ℕ) :
    HasDerivAt (chebyshevNodeExtremaCoefficient n)
      ((n : ℝ) * ((n : ℝ) + 4)) 0 := by
  unfold chebyshevNodeExtremaCoefficient
    upperInverseCoefficient
    coefficientWith
    vandermondeCoefficient
  let a : ℝ := ((n + 1 : ℕ) : ℝ)
  have hlin : HasDerivAt (fun u : ℝ => a * u) a 0 := by
    simpa using HasDerivAt.const_mul a (hasDerivAt_id (0 : ℝ))
  have hden : HasDerivAt (fun u : ℝ => 1 - a * u) (-a) 0 := by
    simpa using hlin.const_sub 1
  have hfrac : HasDerivAt
      (fun u : ℝ => a * u / (1 - a * u)) a 0 := by
    convert hlin.div hden (by norm_num) using 1
    norm_num
  have hone : HasDerivAt
      (fun u : ℝ => 1 + a * u / (1 - a * u)) a 0 := by
    simpa using hfrac.const_add 1
  have hnum := hone.pow n
  have hbase : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hdenpow := hbase.pow (3 * n)
  have hden0 : ((fun u : ℝ => 1 - u) ^ (3 * n)) 0 ≠ 0 := by
    simp
  have hquot := hnum.div hdenpow hden0
  have hfinal := hquot.sub_const 1
  convert hfinal using 1
  all_goals (simp [a]; ring)

/-- Conditional monomial residual specialization at the coefficient stated by
The explicit `h22_24` argument marks the remaining producer
gap: the source invokes to supply this specialization at dimension
`n+1`, whereas the current theorem does not yet derive it from the actual
rounded Stage-II factors.  The derivative theorem above records the printed
`n(n+4)u + O(u²)` first-order coefficient. -/
theorem monomial_residual
    (rm : SourceRoundModel) (huround : rm.u < 1)
    {n : ℕ} (alpha : Fin (n + 1) → ℝ) (halpha : StrictMono alpha)
    (f : Fin (n + 1) → ℂ)

    (hvalid : gammaValid
      (FPModel.exactWithUnitRoundoff rm.u rm.u_nonneg) (n + 1))
    (h22_24 : RoundedUpperFactorInverseBudget rm
      MonomialTheta MonomialBeta MonomialGamma
      (fun i => (alpha i : ℂ)) f
      (upperInverseCoefficient n rm.u)) :
    ∀ i,
      ‖f i -
          (HermiteConfluentVandermondeLike
            (fun q : Fin (n + 1) =>
              PolynomialSequence MonomialTheta
                MonomialBeta MonomialGamma q)
            (fun q => (alpha q : ℂ))).transpose.mulVec
            (VandermondeFactorizationRounded rm.toScalarRoundModel
              MonomialTheta MonomialBeta
              MonomialGamma (fun q => (alpha q : ℂ)) f) i‖ ≤
        chebyshevNodeExtremaCoefficient n rm.u *
          ∑ j : Fin (n + 1),
            matSeqProd (n + 1) (n + n)
                (fun r => NormMatrix
                  (VandermondeFactorizationExactInverseFactorSeq
                    MonomialTheta MonomialBeta
                    MonomialGamma (fun q => (alpha q : ℂ)) r)) i j *
              ‖VandermondeFactorizationRounded rm.toScalarRoundModel
                MonomialTheta MonomialBeta
                MonomialGamma (fun q => (alpha q : ℂ)) f j‖ := by
  have hcontig : ContiguousNodes (fun q => (alpha q : ℂ)) := by
    intro i j hij heq
    have heqr : alpha i = alpha j := Complex.ofReal_injective heq
    exact (ne_of_lt hij (halpha.injective heqr)).elim
  have hc : 0 ≤ upperInverseCoefficient n rm.u := by
    unfold upperInverseCoefficient
      vandermondeCoefficient
    have hv := hvalid
    unfold gammaValid at hv
    dsimp [FPModel.exactWithUnitRoundoff] at hv
    apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg _) rm.u_nonneg
    · linarith
  simpa [chebyshevNodeExtremaCoefficient] using
    actual_residual_bound rm huround
      vandermondeFactorizationMonomial
      (by intro j; norm_num [MonomialTheta])
      (fun q => (alpha q : ℂ)) hcontig f
      (upperInverseCoefficient n rm.u) hc h22_24


end NumStability
