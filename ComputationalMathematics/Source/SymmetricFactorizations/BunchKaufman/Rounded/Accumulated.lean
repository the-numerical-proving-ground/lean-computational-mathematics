import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.MixedPivot
import ComputationalMathematics.Source.SymmetricFactorizations.BunchKaufman.Rounded.Factors
import ComputationalMathematics.Source.SymmetricFactorizations.LDLT.PartialPivoting

/-!
# BunchKaufmanRoundedAccumulated

Canonical owner materialized from the reviewed route contract.
-/

/-
Copyright (c) 2026. Released under Apache 2.0.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.

# Accumulated rounded Bunch--Kaufman factorization

This module proves the global factorization endpoint for the flat permutation
and factors produced from the literal rounded execution.
-/

open scoped BigOperators

namespace NumStability

open SymmetricIndefiniteAnalysis.Mixed

/-! ## Generic one- and two-column block assembly -/

noncomputable def blockOneL {n : Nat}
    (w : Fin n -> Real) (Ls : Fin n -> Fin n -> Real) :
    Fin (n + 1) -> Fin (n + 1) -> Real :=
  fun I J => Fin.cases (Fin.cases 1 (fun _ => 0) J)
    (fun i => Fin.cases (w i) (fun j => Ls i j) J) I

noncomputable def blockOneD {n : Nat} (d : Real)
    (Ds : Fin n -> Fin n -> Real) : Fin (n + 1) -> Fin (n + 1) -> Real :=
  fun I J => Fin.cases (Fin.cases d (fun _ => 0) J)
    (fun i => Fin.cases 0 (fun j => Ds i j) J) I

noncomputable def blockTwoL {n : Nat}
    (W : Fin n -> Fin 2 -> Real) (Ls : Fin n -> Fin n -> Real) :
    Fin (n + 2) -> Fin (n + 2) -> Real :=
  fun I J => Fin.cases
    (Fin.cases 1 (fun K => Fin.cases 0 (fun _ => 0) K) J)
    (fun K => Fin.cases
      (Fin.cases 0 (fun L => Fin.cases 1 (fun _ => 0) L) J)
      (fun i => Fin.cases (W i 0)
        (fun L => Fin.cases (W i 1) (fun j => Ls i j) L) J) K) I

noncomputable def blockTwoD {n : Nat}
    (E : Fin 2 -> Fin 2 -> Real) (Ds : Fin n -> Fin n -> Real) :
    Fin (n + 2) -> Fin (n + 2) -> Real :=
  fun I J => Fin.cases
    (Fin.cases (E 0 0) (fun K => Fin.cases (E 0 1) (fun _ => 0) K) J)
    (fun K => Fin.cases
      (Fin.cases (E 1 0) (fun L => Fin.cases (E 1 1) (fun _ => 0) L) J)
      (fun i => Fin.cases 0
        (fun L => Fin.cases 0 (fun j => Ds i j) L) J) K) I

noncomputable def ldltProduct {n : Nat}
    (L D : Fin n -> Fin n -> Real) : Fin n -> Fin n -> Real :=
  fun i j => ∑ k₁, ∑ k₂, L i k₁ * D k₁ k₂ * L j k₂

@[simp] theorem blockOneL_00 {n : Nat} (w) (Ls) :
    blockOneL (n := n) w Ls 0 0 = 1 := by
  simp [blockOneL]

@[simp] theorem blockOneL_0s {n : Nat} (w) (Ls) (j : Fin n) :
    blockOneL (n := n) w Ls 0 j.succ = 0 := by
  simp [blockOneL]

@[simp] theorem blockOneL_s0 {n : Nat} (w) (Ls) (i : Fin n) :
    blockOneL (n := n) w Ls i.succ 0 = w i := by
  simp [blockOneL]

@[simp] theorem blockOneL_ss {n : Nat} (w) (Ls) (i j : Fin n) :
    blockOneL (n := n) w Ls i.succ j.succ = Ls i j := by
  simp [blockOneL]

@[simp] theorem blockOneD_00 {n : Nat} (d) (Ds) :
    blockOneD (n := n) d Ds 0 0 = d := by
  simp [blockOneD]

@[simp] theorem blockOneD_0s {n : Nat} (d) (Ds) (j : Fin n) :
    blockOneD (n := n) d Ds 0 j.succ = 0 := by
  simp [blockOneD]

@[simp] theorem blockOneD_s0 {n : Nat} (d) (Ds) (i : Fin n) :
    blockOneD (n := n) d Ds i.succ 0 = 0 := by
  simp [blockOneD]

@[simp] theorem blockOneD_ss {n : Nat} (d) (Ds) (i j : Fin n) :
    blockOneD (n := n) d Ds i.succ j.succ = Ds i j := by
  simp [blockOneD]

theorem blockOne_product_00 {n : Nat} (w) (Ls) (d) (Ds) :
    ldltProduct
      (blockOneL (n := n) w Ls)
      (blockOneD (n := n) d Ds) 0 0 = d := by
  simp [ldltProduct, Fin.sum_univ_succ]

theorem blockOne_product_0s {n : Nat} (w) (Ls) (d) (Ds)
    (j : Fin n) :
    ldltProduct
      (blockOneL (n := n) w Ls)
      (blockOneD (n := n) d Ds) 0 j.succ = d * w j := by
  simp [ldltProduct, Fin.sum_univ_succ]

theorem blockOne_product_s0 {n : Nat} (w) (Ls) (d) (Ds)
    (i : Fin n) :
    ldltProduct
      (blockOneL (n := n) w Ls)
      (blockOneD (n := n) d Ds) i.succ 0 = w i * d := by
  simp [ldltProduct, Fin.sum_univ_succ]

theorem blockOne_product_ss {n : Nat} (w) (Ls) (d) (Ds)
    (i j : Fin n) :
    ldltProduct
      (blockOneL (n := n) w Ls)
      (blockOneD (n := n) d Ds) i.succ j.succ =
      w i * d * w j + ldltProduct Ls Ds i j := by
  simp [ldltProduct, Fin.sum_univ_succ]

@[simp] theorem blockTwoL_00 {n : Nat} (W) (Ls) :
    blockTwoL (n := n) W Ls 0 0 = 1 := by
  simp only [blockTwoL, Fin.cases_zero]

theorem blockTwoL_01 {n : Nat} (W) (Ls) :
    blockTwoL (n := n) W Ls 0 (Fin.succ 0) = 0 := by
  simp only [blockTwoL, Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoL_0t {n : Nat} (W) (Ls) (j : Fin n) :
    blockTwoL (n := n) W Ls 0 j.succ.succ = 0 := by
  simp only [blockTwoL, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoL_10 {n : Nat} (W) (Ls) :
    blockTwoL (n := n) W Ls (Fin.succ 0) 0 = 0 := by
  simp only [blockTwoL, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoL_11 {n : Nat} (W) (Ls) :
    blockTwoL (n := n) W Ls (Fin.succ 0) (Fin.succ 0) = 1 := by
  simp only [blockTwoL, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoL_1t {n : Nat} (W) (Ls) (j : Fin n) :
    blockTwoL (n := n) W Ls (Fin.succ 0) j.succ.succ = 0 := by
  simp only [blockTwoL, Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoL_t0 {n : Nat} (W) (Ls) (i : Fin n) :
    blockTwoL (n := n) W Ls i.succ.succ 0 = W i 0 := by
  simp only [blockTwoL, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoL_t1 {n : Nat} (W) (Ls) (i : Fin n) :
    blockTwoL (n := n) W Ls i.succ.succ (Fin.succ 0) = W i 1 := by
  simp only [blockTwoL, Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoL_tt {n : Nat} (W) (Ls) (i j : Fin n) :
    blockTwoL (n := n) W Ls i.succ.succ j.succ.succ = Ls i j := by
  simp only [blockTwoL, Fin.cases_succ]

/- The first generic version of these reductions used `embedTwo` under
`fin_cases`; proof-irrelevant `Fin` witnesses made that interface brittle.
The source-facing reductions below use the literal coordinates 0 and 1. -/
/-
@[simp] theorem blockTwoD_pp {n : Nat}
    (E : Fin 2 -> Fin 2 -> Real) (Ds) (p q : Fin 2) :
    blockTwoD (n := n) E Ds (embedTwo n p) (embedTwo n q) = E p q := by
  fin_cases p <;> fin_cases q <;>
    simp only [embedTwo_zero, embedTwo_one, blockTwoD,
      Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoD_pt {n : Nat} (E) (Ds)
    (p : Fin 2) (j : Fin n) :
    blockTwoD (n := n) E Ds (embedTwo n p) j.succ.succ = 0 := by
  fin_cases p <;>
    simp only [embedTwo_zero, embedTwo_one, blockTwoD,
      Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoD_tp {n : Nat} (E) (Ds)
    (i : Fin n) (q : Fin 2) :
    blockTwoD (n := n) E Ds i.succ.succ (embedTwo n q) = 0 := by
  fin_cases q <;>
    simp only [embedTwo_zero, embedTwo_one, blockTwoD,
      Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoD_tt {n : Nat} (E) (Ds) (i j : Fin n) :
    blockTwoD (n := n) E Ds i.succ.succ j.succ.succ = Ds i j := by
  simp only [blockTwoD, Fin.cases_succ]

theorem blockTwo_product_pp {n : Nat} (W) (Ls)
    (E : Fin 2 -> Fin 2 -> Real) (Ds) (p q : Fin 2) :
    ldltProduct
      (blockTwoL (n := n) W Ls)
      (blockTwoD (n := n) E Ds)
      (embedTwo n p) (embedTwo n q) = E p q := by
  fin_cases p <;> fin_cases q <;>
    simp only [embedTwo_zero, embedTwo_one, ldltProduct, sum_fin_add_two,
      blockTwoL_00, blockTwoL_01,
      blockTwoL_10, blockTwoL_11,
      blockTwoL_0t, blockTwoL_1t,
      blockTwoD_pp, blockTwoD_pt,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      Finset.sum_const_zero]

theorem blockTwo_product_pt {n : Nat} (W) (Ls)
    (E : Fin 2 -> Fin 2 -> Real) (Ds) (p : Fin 2) (j : Fin n) :
    ldltProduct
      (blockTwoL (n := n) W Ls)
      (blockTwoD (n := n) E Ds)
      (embedTwo n p) j.succ.succ = ∑ q : Fin 2, E p q * W j q := by
  fin_cases p <;>
    simp only [embedTwo_zero, embedTwo_one, ldltProduct, sum_fin_add_two,
      blockTwoL_00, blockTwoL_01,
      blockTwoL_10, blockTwoL_11,
      blockTwoL_0t, blockTwoL_1t,
      blockTwoL_t0, blockTwoL_t1,
      blockTwoL_tt, blockTwoD_pp,
      blockTwoD_pt, zero_mul, mul_zero, one_mul, mul_one,
      add_zero, zero_add, Finset.sum_const_zero, Fin.sum_univ_two]

theorem blockTwo_product_tp {n : Nat} (W) (Ls)
    (E : Fin 2 -> Fin 2 -> Real) (Ds) (i : Fin n) (q : Fin 2) :
    ldltProduct
      (blockTwoL (n := n) W Ls)
      (blockTwoD (n := n) E Ds)
      i.succ.succ (embedTwo n q) = ∑ p : Fin 2, W i p * E p q := by
  fin_cases q <;>
    simp only [embedTwo_zero, embedTwo_one, ldltProduct, sum_fin_add_two,
      blockTwoL_00, blockTwoL_01,
      blockTwoL_10, blockTwoL_11,
      blockTwoL_0t, blockTwoL_1t,
      blockTwoL_t0, blockTwoL_t1,
      blockTwoL_tt, blockTwoD_pp,
      blockTwoD_tp, blockTwoD_tt,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
      Finset.sum_const_zero, Fin.sum_univ_two]

theorem blockTwo_product_tt {n : Nat} (W) (Ls)
    (E : Fin 2 -> Fin 2 -> Real) (Ds) (i j : Fin n) :
    ldltProduct
      (blockTwoL (n := n) W Ls)
      (blockTwoD (n := n) E Ds) i.succ.succ j.succ.succ =
      (∑ p : Fin 2, ∑ q : Fin 2, W i p * E p q * W j q) +
        ldltProduct Ls Ds i j := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt, blockTwoD_pp,
    blockTwoD_pt, blockTwoD_tp,
    blockTwoD_tt, zero_mul, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

/-! ## Absolute-product splits -/

theorem blockOne_absProduct_ss {n : Nat} (w) (Ls) (d) (Ds)
    (i j : Fin n) :
    bunchKaufmanProductEntry (n + 1)
      (blockOneL w Ls) (blockOneD d Ds)
      i.succ j.succ =
      |w i| * |d| * |w j| +
        bunchKaufmanProductEntry n Ls Ds i j := by
  simp [bunchKaufmanProductEntry, Fin.sum_univ_succ]

theorem blockTwo_absProduct_tt {n : Nat} (W) (Ls) (E) (Ds)
    (i j : Fin n) :
    bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      i.succ.succ j.succ.succ =
      (∑ p : Fin 2, ∑ q : Fin 2, |W i p| * |E p q| * |W j q|) +
        bunchKaufmanProductEntry n Ls Ds i j := by
  simp only [bunchKaufmanProductEntry, sum_fin_add_two,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt, blockTwoD_pp,
    blockTwoD_pt, blockTwoD_tp,
    blockTwoD_tt, abs_zero, abs_one, zero_mul, mul_zero,
    one_mul, add_zero, zero_add, Finset.sum_const_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

theorem symmetricFactorBlockTwo_absProduct_pt {n : Nat} (W) (Ls) (E) (Ds)
    (p : Fin 2) (j : Fin n) :
    bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      (embedTwo n p) j.succ.succ = ∑ q : Fin 2, |E p q| * |W j q| := by
  fin_cases p <;>
    simp only [embedTwo_zero, embedTwo_one, bunchKaufmanProductEntry,
      sum_fin_add_two,
      blockTwoL_00, blockTwoL_01,
      blockTwoL_10, blockTwoL_11,
      blockTwoL_0t, blockTwoL_1t,
      blockTwoL_t0, blockTwoL_t1,
      blockTwoL_tt, blockTwoD_pp,
      blockTwoD_pt, abs_zero, abs_one, zero_mul, mul_zero,
      one_mul, add_zero, zero_add, Finset.sum_const_zero,
      Fin.sum_univ_two]

theorem symmetricFactorBlockTwo_absProduct_tp {n : Nat} (W) (Ls) (E) (Ds)
    (i : Fin n) (q : Fin 2) :
    bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      i.succ.succ (embedTwo n q) = ∑ p : Fin 2, |W i p| * |E p q| := by
  fin_cases q <;>
    simp only [embedTwo_zero, embedTwo_one, bunchKaufmanProductEntry,
      sum_fin_add_two,
      blockTwoL_00, blockTwoL_01,
      blockTwoL_10, blockTwoL_11,
      blockTwoL_0t, blockTwoL_1t,
      blockTwoL_t0, blockTwoL_t1,
      blockTwoL_tt, blockTwoD_pp,
      blockTwoD_tp, blockTwoD_tt,
      abs_zero, abs_one, zero_mul, mul_zero, one_mul, add_zero,
      zero_add, Finset.sum_const_zero, Fin.sum_univ_two]

-/

@[simp] theorem blockTwoD_00 {n : Nat} (E) (Ds) :
    blockTwoD (n := n) E Ds 0 0 = E 0 0 := by
  simp only [blockTwoD, Fin.cases_zero]

theorem blockTwoD_01 {n : Nat} (E) (Ds) :
    blockTwoD (n := n) E Ds 0 (Fin.succ 0) = E 0 1 := by
  simp only [blockTwoD, Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoD_0t {n : Nat} (E) (Ds) (j : Fin n) :
    blockTwoD (n := n) E Ds 0 j.succ.succ = 0 := by
  simp only [blockTwoD, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoD_10 {n : Nat} (E) (Ds) :
    blockTwoD (n := n) E Ds (Fin.succ 0) 0 = E 1 0 := by
  simp only [blockTwoD, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoD_11 {n : Nat} (E) (Ds) :
    blockTwoD (n := n) E Ds (Fin.succ 0) (Fin.succ 0) = E 1 1 := by
  simp only [blockTwoD, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoD_1t {n : Nat} (E) (Ds) (j : Fin n) :
    blockTwoD (n := n) E Ds (Fin.succ 0) j.succ.succ = 0 := by
  simp only [blockTwoD, Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoD_t0 {n : Nat} (E) (Ds) (i : Fin n) :
    blockTwoD (n := n) E Ds i.succ.succ 0 = 0 := by
  simp only [blockTwoD, Fin.cases_zero, Fin.cases_succ]

theorem blockTwoD_t1 {n : Nat} (E) (Ds) (i : Fin n) :
    blockTwoD (n := n) E Ds i.succ.succ (Fin.succ 0) = 0 := by
  simp only [blockTwoD, Fin.cases_zero, Fin.cases_succ]

@[simp] theorem blockTwoD_tt {n : Nat} (E) (Ds) (i j : Fin n) :
    blockTwoD (n := n) E Ds i.succ.succ j.succ.succ = Ds i j := by
  simp only [blockTwoD, Fin.cases_succ]

theorem blockTwo_product_00 {n : Nat} (W) (Ls) (E) (Ds) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) 0 0 = E 0 0 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_00, blockTwoL_01,
    blockTwoL_0t, blockTwoD_00,
    zero_mul, mul_zero, one_mul, mul_one, add_zero,
    Finset.sum_const_zero]

theorem blockTwo_product_01 {n : Nat} (W) (Ls) (E) (Ds) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) 0 (Fin.succ 0) = E 0 1 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_00, blockTwoL_01,
    blockTwoL_10, blockTwoL_11,
    blockTwoL_0t, blockTwoL_1t,
    blockTwoD_01,
    zero_mul, mul_zero, one_mul, mul_one,
    add_zero, zero_add, Finset.sum_const_zero]

theorem blockTwo_product_10 {n : Nat} (W) (Ls) (E) (Ds) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) (Fin.succ 0) 0 = E 1 0 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_00, blockTwoL_01,
    blockTwoL_10, blockTwoL_11,
    blockTwoL_0t, blockTwoL_1t,
    blockTwoD_10,
    zero_mul, mul_zero, one_mul, mul_one,
    add_zero, zero_add, Finset.sum_const_zero]

theorem blockTwo_product_11 {n : Nat} (W) (Ls) (E) (Ds) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) (Fin.succ 0) (Fin.succ 0) = E 1 1 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_10, blockTwoL_11,
    blockTwoL_1t,
    blockTwoD_11,
    zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
    Finset.sum_const_zero]

theorem blockTwo_product_0t {n : Nat} (W) (Ls) (E) (Ds)
    (j : Fin n) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) 0 j.succ.succ =
      E 0 0 * W j 0 + E 0 1 * W j 1 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_00, blockTwoL_01,
    blockTwoL_0t, blockTwoL_t0,
    blockTwoL_t1, blockTwoL_tt,
    blockTwoD_00, blockTwoD_01,
    blockTwoD_0t, zero_mul, mul_zero, one_mul,
    add_zero, Finset.sum_const_zero]

theorem blockTwo_product_1t {n : Nat} (W) (Ls) (E) (Ds)
    (j : Fin n) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) (Fin.succ 0) j.succ.succ =
      E 1 0 * W j 0 + E 1 1 * W j 1 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_10, blockTwoL_11,
    blockTwoL_1t, blockTwoL_t0,
    blockTwoL_t1, blockTwoL_tt,
    blockTwoD_10, blockTwoD_11,
    blockTwoD_1t, zero_mul, mul_zero, one_mul,
    add_zero, zero_add, Finset.sum_const_zero]

theorem blockTwo_product_t0 {n : Nat} (W) (Ls) (E) (Ds)
    (i : Fin n) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) i.succ.succ 0 =
      W i 0 * E 0 0 + W i 1 * E 1 0 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_00, blockTwoL_01,
    blockTwoL_0t, blockTwoL_t0,
    blockTwoL_t1, blockTwoL_tt,
    blockTwoD_00, blockTwoD_10,
    blockTwoD_t0,
    mul_zero, mul_one,
    add_zero, Finset.sum_const_zero]

theorem blockTwo_product_t1 {n : Nat} (W) (Ls) (E) (Ds)
    (i : Fin n) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) i.succ.succ (Fin.succ 0) =
      W i 0 * E 0 1 + W i 1 * E 1 1 := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_10, blockTwoL_11,
    blockTwoL_1t, blockTwoL_t0,
    blockTwoL_t1, blockTwoL_tt,
    blockTwoD_01,
    blockTwoD_11, blockTwoD_t1,
    mul_zero, mul_one,
    add_zero, zero_add, Finset.sum_const_zero]

noncomputable def blockTwoPivotPath {n : Nat}
    (W : Fin n -> Fin 2 -> Real) (E : Fin 2 -> Fin 2 -> Real)
    (i j : Fin n) : Real :=
  ∑ p : Fin 2, ∑ q : Fin 2, W i p * E p q * W j q

theorem blockTwo_product_tt {n : Nat} (W) (Ls) (E) (Ds)
    (i j : Fin n) :
    ldltProduct (blockTwoL (n := n) W Ls)
      (blockTwoD E Ds) i.succ.succ j.succ.succ =
      blockTwoPivotPath W E i j +
        ldltProduct Ls Ds i j := by
  simp only [ldltProduct, sum_fin_add_two,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt, blockTwoD_00,
    blockTwoD_01, blockTwoD_10,
    blockTwoD_11, blockTwoD_0t,
    blockTwoD_1t, blockTwoD_t0,
    blockTwoD_t1, blockTwoD_tt,
    zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
  rw [blockTwoPivotPath, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]

/-! ## Absolute-product splits -/

theorem blockOne_absProduct_ss' {n : Nat} (w) (Ls) (d) (Ds)
    (i j : Fin n) :
    bunchKaufmanProductEntry (n + 1)
      (blockOneL w Ls) (blockOneD d Ds)
      i.succ j.succ =
      |w i| * |d| * |w j| +
        bunchKaufmanProductEntry n Ls Ds i j := by
  simp [bunchKaufmanProductEntry, Fin.sum_univ_succ]

noncomputable def blockTwoPivotPathAbs {n : Nat}
    (W : Fin n -> Fin 2 -> Real) (E : Fin 2 -> Fin 2 -> Real)
    (i j : Fin n) : Real :=
  ∑ p : Fin 2, ∑ q : Fin 2, |W i p| * |E p q| * |W j q|

theorem blockTwo_absProduct_tt' {n : Nat} (W) (Ls) (E) (Ds)
    (i j : Fin n) :
    bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      i.succ.succ j.succ.succ =
      blockTwoPivotPathAbs W E i j +
        bunchKaufmanProductEntry n Ls Ds i j := by
  simp only [bunchKaufmanProductEntry, sum_fin_add_two,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt, blockTwoD_00,
    blockTwoD_01, blockTwoD_10,
    blockTwoD_11, blockTwoD_0t,
    blockTwoD_1t, blockTwoD_t0,
    blockTwoD_t1, blockTwoD_tt,
    abs_zero, zero_mul, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  rw [blockTwoPivotPathAbs, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]

theorem blockTwo_absProduct_0t' {n : Nat} (W) (Ls) (E) (Ds)
    (j : Fin n) :
  bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      0 j.succ.succ = ∑ q : Fin 2, |E 0 q| * |W j q| := by
  rw [Fin.sum_univ_two]
  simp only [bunchKaufmanProductEntry, sum_fin_add_two,
    blockTwoL_00, blockTwoL_01,
    blockTwoL_0t,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt, blockTwoD_00,
    blockTwoD_01, blockTwoD_0t,
    blockTwoD_10, blockTwoD_11,
    blockTwoD_1t, blockTwoD_t0,
    blockTwoD_t1, blockTwoD_tt,
    abs_zero, abs_one, zero_mul, mul_zero, one_mul,
    add_zero, Finset.sum_const_zero]

theorem blockTwo_absProduct_1t' {n : Nat} (W) (Ls) (E) (Ds)
    (j : Fin n) :
    bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      (Fin.succ 0) j.succ.succ = ∑ q : Fin 2, |E 1 q| * |W j q| := by
  rw [Fin.sum_univ_two]
  simp only [bunchKaufmanProductEntry, sum_fin_add_two,
    blockTwoL_10, blockTwoL_11,
    blockTwoL_1t,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt, blockTwoD_00,
    blockTwoD_01, blockTwoD_0t,
    blockTwoD_10, blockTwoD_11,
    blockTwoD_1t, blockTwoD_t0,
    blockTwoD_t1, blockTwoD_tt,
    abs_zero, abs_one, zero_mul, mul_zero, one_mul,
    add_zero, zero_add, Finset.sum_const_zero]

theorem blockTwo_absProduct_t0' {n : Nat} (W) (Ls) (E) (Ds)
    (i : Fin n) :
    bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      i.succ.succ 0 = ∑ p : Fin 2, |W i p| * |E p 0| := by
  rw [Fin.sum_univ_two]
  simp only [bunchKaufmanProductEntry, sum_fin_add_two,
    blockTwoL_00, blockTwoL_01,
    blockTwoL_0t,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt, blockTwoD_00,
    blockTwoD_10,
    blockTwoD_t0,
    abs_zero, abs_one, mul_zero, mul_one,
    add_zero, Finset.sum_const_zero]

theorem blockTwo_absProduct_t1' {n : Nat} (W) (Ls) (E) (Ds)
    (i : Fin n) :
    bunchKaufmanProductEntry (n + 2)
      (blockTwoL W Ls) (blockTwoD E Ds)
      i.succ.succ (Fin.succ 0) = ∑ p : Fin 2, |W i p| * |E p 1| := by
  rw [Fin.sum_univ_two]
  simp only [bunchKaufmanProductEntry, sum_fin_add_two,
    blockTwoL_10, blockTwoL_11,
    blockTwoL_1t,
    blockTwoL_t0, blockTwoL_t1,
    blockTwoL_tt,
    blockTwoD_01,
    blockTwoD_11,
    blockTwoD_t1,
    abs_zero, abs_one, mul_zero, mul_one,
    add_zero, zero_add, Finset.sum_const_zero]

end NumStability
