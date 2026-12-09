/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.StructuredLinearSystems.Vandermonde.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

namespace NumStability

open scoped BigOperators Matrix.Norms.L2Operator

/-! # Chebyshev--Vandermonde conditioning

This file formalizes, *
(431) and its
 solution. The matrices below are the actual finite
Chebyshev-evaluation matrices at the printed nodes.  Their discrete
orthogonality is proved from finite trigonometric sums; it is not supplied as
a hypothesis.

The source's parameter `n` gives an `(n+1) x (n+1)` matrix.  The exact
`sqrt 2` assertion at the zeros needs `n >= 1`: at `n = 0` the matrix is
`[1]` and its condition number is one.  The extrema assertion also uses its
natural domain `n >= 1`, because its nodes contain division by `n`.
-/

section TrigonometricSums

/-- Elementary finite telescoping identity used in both discrete cosine
orthogonality proofs. -/
lemma sum_succ_sub (N : Nat) (f : Nat -> Real) :
    (Finset.range N).sum (fun j => f (j + 1) - f j) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Midpoint-grid cosine sum, before specializing the mesh width. -/
lemma midpoint_cos_telescope (N : Nat) (a : Real) :
    2 * Real.sin (a / 2) *
        (Finset.range N).sum
          (fun j => Real.cos (((j : Real) + 1 / 2) * a)) =
      Real.sin ((N : Real) * a) := by
  rw [Finset.mul_sum]
  calc
    (Finset.range N).sum
        (fun j => (2 * Real.sin (a / 2)) *
          Real.cos (((j : Real) + 1 / 2) * a)) =
        (Finset.range N).sum
          (fun j => Real.sin (((j : Real) + 1) * a) -
            Real.sin ((j : Real) * a)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hdiff :
          ((((j : Real) + 1) * a - (j : Real) * a) / 2) = a / 2 := by
        ring
      have hsum :
          ((((j : Real) + 1) * a + (j : Real) * a) / 2) =
            ((j : Real) + 1 / 2) * a := by
        ring
      rw [Real.sin_sub_sin, hdiff, hsum]
    _ = Real.sin ((N : Real) * a) - Real.sin 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] using
        sum_succ_sub N
          (fun j => Real.sin ((j : Real) * a))
    _ = Real.sin ((N : Real) * a) := by simp

/-- Every nonconstant midpoint-grid cosine mode below the Nyquist frequency
has zero discrete mean. -/
lemma midpoint_cos_sum_eq_zero
    (N k : Nat) (hN : 0 < N) (hk0 : 0 < k) (hkN : k < 2 * N) :
    (Finset.range N).sum
        (fun j => Real.cos (((j : Real) + 1 / 2) *
          ((k : Real) * Real.pi / (N : Real)))) = 0 := by
  let a : Real := (k : Real) * Real.pi / (N : Real)
  have ha2_pos : 0 < a / 2 := by
    dsimp [a]
    positivity
  have ha2_lt : a / 2 < Real.pi := by
    dsimp [a]
    have hNR : (0 : Real) < (N : Real) := by exact_mod_cast hN
    have hkNR : (k : Real) < 2 * (N : Real) := by exact_mod_cast hkN
    calc
      (k : Real) * Real.pi / (N : Real) / 2 =
          ((k : Real) / (2 * (N : Real))) * Real.pi := by ring
      _ < 1 * Real.pi := by
        gcongr
        exact (div_lt_one (by positivity : (0 : Real) < 2 * (N : Real))).2 hkNR
      _ = Real.pi := one_mul _
  have hsin : Real.sin (a / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ha2_pos ha2_lt).ne'
  have hNa : Real.sin ((N : Real) * a) = 0 := by
    have hNR : (N : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    have heq : (N : Real) * a = (k : Real) * Real.pi := by
      dsimp [a]
      field_simp
    rw [heq]
    exact Real.sin_nat_mul_pi k
  have htel := midpoint_cos_telescope N a
  rw [hNa] at htel
  have hcoef : 2 * Real.sin (a / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin
  exact (mul_eq_zero.mp htel).resolve_left hcoef

/-- Endpoint half-weights used by the extrema grid (the diagonal `D` in
22.7). The subtraction form makes the two endpoint corrections
explicit and is valid on the intended domain `n > 0`. -/
noncomputable def endpointWeight (n j : Nat) : Real :=
  1 - (if j = 0 then 1 / 2 else 0) - (if j = n then 1 / 2 else 0)

lemma endpointWeight_zero (n : Nat) (hn : 0 < n) :
    endpointWeight n 0 = 1 / 2 := by
  simp [endpointWeight, (Nat.ne_of_gt hn).symm]
  norm_num

lemma endpointWeight_last (n : Nat) (hn : 0 < n) :
    endpointWeight n n = 1 / 2 := by
  simp [endpointWeight, Nat.ne_of_gt hn]
  norm_num

lemma endpointWeight_interior
    (n j : Nat) (hj0 : j ≠ 0) (hjn : j ≠ n) :
    endpointWeight n j = 1 := by
  simp [endpointWeight, hj0, hjn]

/-- A weighted range sum is the full sum with half of each endpoint removed. -/
lemma endpointWeight_sum
    (n : Nat) (_hn : 0 < n) (f : Nat -> Real) :
    (Finset.range (n + 1)).sum
        (fun j => endpointWeight n j * f j) =
      (Finset.range (n + 1)).sum f - (f 0 + f n) / 2 := by
  simp_rw [endpointWeight, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp [add_div]
  ring

/-- Trapezoidally weighted cosine sum on `0, a, ..., n*a`, before
specializing `a`. -/
lemma endpoint_cos_telescope
    (n : Nat) (hn : 0 < n) (a : Real) :
    2 * Real.sin (a / 2) *
        (Finset.range (n + 1)).sum
          (fun j => endpointWeight n j *
            Real.cos ((j : Real) * a)) =
      Real.sin ((n : Real) * a) * Real.cos (a / 2) := by
  rw [endpointWeight_sum n hn]
  rw [mul_sub]
  have hfull :
      2 * Real.sin (a / 2) *
          (Finset.range (n + 1)).sum (fun j => Real.cos ((j : Real) * a)) =
        Real.sin (((n : Real) + 1 / 2) * a) + Real.sin (a / 2) := by
    rw [Finset.mul_sum]
    calc
      (Finset.range (n + 1)).sum
          (fun j => (2 * Real.sin (a / 2)) * Real.cos ((j : Real) * a)) =
          (Finset.range (n + 1)).sum
            (fun j => Real.sin ((((j : Real) + 1) - 1 / 2) * a) -
              Real.sin (((j : Real) - 1 / 2) * a)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hdiff :
            (((((j : Real) + 1) - 1 / 2) * a -
              ((j : Real) - 1 / 2) * a) / 2) = a / 2 := by
          ring
        have hsum :
            (((((j : Real) + 1) - 1 / 2) * a +
              ((j : Real) - 1 / 2) * a) / 2) = (j : Real) * a := by
          ring
        rw [Real.sin_sub_sin, hdiff, hsum]
      _ = Real.sin ((((n : Real) + 1) - 1 / 2) * a) -
            Real.sin ((0 - 1 / 2) * a) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
          sum_succ_sub (n + 1)
            (fun j => Real.sin (((j : Real) - 1 / 2) * a))
      _ = Real.sin (((n : Real) + 1 / 2) * a) + Real.sin (a / 2) := by
        have hneg :
            Real.sin ((0 - 1 / 2) * a) = -Real.sin (a / 2) := by
          rw [show (0 - 1 / 2) * a = -(a / 2) by ring, Real.sin_neg]
        rw [hneg]
        norm_num [Nat.cast_add, Nat.cast_one]
        congr 1
        ring
  rw [hfull]
  have hcorr :
      2 * Real.sin (a / 2) *
          ((Real.cos (((0 : Nat) : Real) * a) +
              Real.cos ((n : Real) * a)) / 2) =
        Real.sin (a / 2) * (1 + Real.cos ((n : Real) * a)) := by
    norm_num
    ring
  rw [hcorr]
  have hadd :
      Real.sin (((n : Real) + 1 / 2) * a) =
        Real.sin ((n : Real) * a) * Real.cos (a / 2) +
          Real.cos ((n : Real) * a) * Real.sin (a / 2) := by
    convert Real.sin_add ((n : Real) * a) (a / 2) using 1
    ring
  rw [hadd]
  ring

/-- All nonconstant extrema-grid cosine modes strictly below frequency
`2*n` have zero endpoint-weighted mean. -/
lemma endpoint_cos_sum_eq_zero
    (n k : Nat) (hn : 0 < n) (hk0 : 0 < k) (hkn : k < 2 * n) :
    (Finset.range (n + 1)).sum
        (fun j => endpointWeight n j *
          Real.cos ((j : Real) * ((k : Real) * Real.pi / (n : Real)))) = 0 := by
  let a : Real := (k : Real) * Real.pi / (n : Real)
  have ha2_pos : 0 < a / 2 := by
    dsimp [a]
    positivity
  have ha2_lt : a / 2 < Real.pi := by
    dsimp [a]
    have hnR : (0 : Real) < (n : Real) := by exact_mod_cast hn
    have hkR : (k : Real) < 2 * (n : Real) := by exact_mod_cast hkn
    calc
      (k : Real) * Real.pi / (n : Real) / 2 =
          ((k : Real) / (2 * (n : Real))) * Real.pi := by ring
      _ < 1 * Real.pi := by
        gcongr
        exact (div_lt_one (by positivity : (0 : Real) < 2 * (n : Real))).2 hkR
      _ = Real.pi := one_mul _
  have hsin : Real.sin (a / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ha2_pos ha2_lt).ne'
  have hna : Real.sin ((n : Real) * a) = 0 := by
    have hnR : (n : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have heq : (n : Real) * a = (k : Real) * Real.pi := by
      dsimp [a]
      field_simp
    rw [heq]
    exact Real.sin_nat_mul_pi k
  have htel := endpoint_cos_telescope n hn a
  rw [hna, zero_mul] at htel
  have hcoef : 2 * Real.sin (a / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin
  exact (mul_eq_zero.mp htel).resolve_left hcoef

/-- The endpoint weights sum to `n`. -/
lemma endpointWeight_sum_one (n : Nat) (hn : 0 < n) :
    (Finset.range (n + 1)).sum
        (fun j => endpointWeight n j) = (n : Real) := by
  simpa using endpointWeight_sum n hn (fun _ => (1 : Real))

end TrigonometricSums

section Matrices

/-- The actual Chebyshev--Vandermonde-like matrix `T=(T_i(alpha_j))` in
the row-polynomial/column-node orientation. -/
noncomputable def chebyshevVandermonde {N : Nat}
    (alpha : Fin N -> Real) : Fin N -> Fin N -> Real :=
  fun i j => (Polynomial.Chebyshev.T Real (i.val : Int)).eval (alpha j)

/-- Midpoint angles for the zeros of `T_(n+1)`. -/
noncomputable def zeroAngle (n : Nat)
    (j : Fin (n + 1)) : Real :=
  ((j.val : Real) + 1 / 2) * Real.pi / (n + 1 : Nat)

/-- The printed zeros `alpha_j=cos((j+1/2)pi/(n+1))`. -/
noncomputable def zeroNodes (n : Nat) :
    Fin (n + 1) -> Real :=
  fun j => Real.cos (zeroAngle n j)

/-- The first matrix in. -/
noncomputable def chebyshevNodeExtremaZeroMatrix (n : Nat) :
    Fin (n + 1) -> Fin (n + 1) -> Real :=
  chebyshevVandermonde
    (zeroNodes n)

/-- On the printed zero nodes, the Chebyshev evaluation entries are the
corresponding DCT-II cosines. -/
theorem zeroMatrix_apply (n : Nat)
    (i j : Fin (n + 1)) :
    chebyshevNodeExtremaZeroMatrix n i j =
      Real.cos ((i.val : Real) * zeroAngle n j) := by
  simp [chebyshevNodeExtremaZeroMatrix,
    chebyshevVandermonde,
    zeroNodes]

/-- The nodes used in the first part really are zeros of `T_(n+1)`. -/
theorem zeroNodes_are_roots (n : Nat)
    (j : Fin (n + 1)) :
    (Polynomial.Chebyshev.T Real ((n + 1 : Nat) : Int)).eval
        (zeroNodes n j) = 0 := by
  rw [zeroNodes, Polynomial.Chebyshev.T_real_cos]
  rw [Real.cos_eq_zero_iff]
  refine ⟨j.val, ?_⟩
  dsimp [zeroAngle]
  push_cast
  field_simp

/-- Extrema-grid angles `j*pi/n`, on their natural domain `n>0`. -/
noncomputable def extremaAngle (n : Nat)
    (j : Fin (n + 1)) : Real :=
  (j.val : Real) * Real.pi / (n : Real)

/-- The extrema nodes of `T_n`. -/
noncomputable def extremaNodes (n : Nat) :
    Fin (n + 1) -> Real :=
  fun j => Real.cos (extremaAngle n j)

/-- The second matrix in. -/
noncomputable def extremaMatrix (n : Nat) :
    Fin (n + 1) -> Fin (n + 1) -> Real :=
  chebyshevVandermonde
    (extremaNodes n)

/-- On extrema nodes, the Chebyshev evaluation entries are DCT-I cosines. -/
theorem extremaMatrix_apply (n : Nat)
    (i j : Fin (n + 1)) :
    extremaMatrix n i j =
      Real.cos ((i.val : Real) * extremaAngle n j) := by
  simp [extremaMatrix,
    chebyshevVandermonde,
    extremaNodes]

/-- At the extrema nodes, `T_n(alpha_j)=(-1)^j`. -/
theorem extremaNodes_are_extrema
    (n : Nat) (hn : 0 < n) (j : Fin (n + 1)) :
    (Polynomial.Chebyshev.T Real (n : Int)).eval
        (extremaNodes n j) = (-1 : Real) ^ j.val := by
  rw [extremaNodes, Polynomial.Chebyshev.T_real_cos]
  change Real.cos ((n : Real) * extremaAngle n j) =
    (-1 : Real) ^ j.val
  have hnR : (n : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have heq : (n : Real) * extremaAngle n j =
      (j.val : Real) * Real.pi := by
    dsimp [extremaAngle]
    field_simp
  rw [heq]
  exact Real.cos_nat_mul_pi j.val

end Matrices

section ZeroOrthogonality

/-- A nonzero DCT-II mode has zero sum on the actual zero-node grid. -/
lemma zero_mode_sum
    (n k : Nat) (hk0 : 0 < k) (hk : k < 2 * (n + 1)) :
    ∑ j : Fin (n + 1),
        Real.cos ((k : Real) * zeroAngle n j) = 0 := by
  change (∑ j : Fin (n + 1),
      Real.cos ((k : Real) *
        (((j.val : Real) + 1 / 2) * Real.pi / (n + 1 : Nat)))) = 0
  rw [Fin.sum_univ_eq_sum_range
    (fun j : Nat => Real.cos ((k : Real) *
      (((j : Real) + 1 / 2) * Real.pi / (n + 1 : Nat)))) (n + 1)]
  convert midpoint_cos_sum_eq_zero
      (n + 1) k (Nat.zero_lt_succ n) hk0 hk using 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  simp
  ring

/-- Product-to-sum identity over the DCT-II grid. -/
lemma zero_product_sum_twice
    (n : Nat) (r s : Fin (n + 1)) :
    2 * (∑ j : Fin (n + 1),
        Real.cos ((r.val : Real) * zeroAngle n j) *
          Real.cos ((s.val : Real) * zeroAngle n j)) =
      (∑ j : Fin (n + 1),
        Real.cos (((r.val : Real) - (s.val : Real)) *
          zeroAngle n j)) +
      (∑ j : Fin (n + 1),
        Real.cos (((r.val : Real) + (s.val : Real)) *
          zeroAngle n j)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  convert Real.two_mul_cos_mul_cos
      ((r.val : Real) * zeroAngle n j)
      ((s.val : Real) * zeroAngle n j) using 1 <;> ring

/-- 22.7, first discrete orthogonality identity, entrywise.
The zeroth Chebyshev row has squared norm `n+1`; every other row has
squared norm `(n+1)/2`. -/
theorem zero_discrete_orthogonality
    (n : Nat) (r s : Fin (n + 1)) :
    ∑ j : Fin (n + 1),
        chebyshevNodeExtremaZeroMatrix n r j *
          chebyshevNodeExtremaZeroMatrix n s j =
      if r = s then
        if r.val = 0 then (n + 1 : Real) else (n + 1 : Real) / 2
      else 0 := by
  simp_rw [zeroMatrix_apply]
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left rfl]
    by_cases hr0 : r.val = 0
    · rw [ite_eq_left hr0]
      have hr : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr0
      subst r
      simp
    · rw [ite_eq_right hr0]
      have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
      have h2r : 2 * r.val < 2 * (n + 1) := by omega
      have hmode := zero_mode_sum n (2 * r.val)
        (Nat.mul_pos (by norm_num) hrpos) h2r
      have htwice := zero_product_sum_twice n r r
      have hdiff :
          (∑ j : Fin (n + 1),
            Real.cos (((r.val : Real) - (r.val : Real)) *
              zeroAngle n j)) = (n + 1 : Real) := by simp
      have hsum :
          (∑ j : Fin (n + 1),
            Real.cos (((r.val : Real) + (r.val : Real)) *
              zeroAngle n j)) = 0 := by
        convert hmode using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        norm_cast
        ring
      rw [hdiff, hsum, add_zero] at htwice
      linarith
  · rw [ite_eq_right hrs]
    rcases lt_or_gt_of_ne (fun h => hrs (Fin.ext h)) with hrslt | hrslt
    · have hdpos : 0 < s.val - r.val := Nat.sub_pos_of_lt hrslt
      have hdlt : s.val - r.val < 2 * (n + 1) := by omega
      have hsumpos : 0 < r.val + s.val := by omega
      have hsumlt : r.val + s.val < 2 * (n + 1) := by omega
      have hdiff := zero_mode_sum n (s.val - r.val)
        hdpos hdlt
      have hsum := zero_mode_sum n (r.val + s.val)
        hsumpos hsumlt
      have htwice := zero_product_sum_twice n r s
      have hdiff' :
          (∑ j : Fin (n + 1),
            Real.cos (((r.val : Real) - (s.val : Real)) *
              zeroAngle n j)) = 0 := by
        rw [← hdiff]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Real.cos_neg]
        congr 1
        rw [Nat.cast_sub (le_of_lt hrslt)]
        ring
      have hsum' :
          (∑ j : Fin (n + 1),
            Real.cos (((r.val : Real) + (s.val : Real)) *
              zeroAngle n j)) = 0 := by
        convert hsum using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        norm_cast
      rw [hdiff', hsum', add_zero] at htwice
      linarith
    · have hdpos : 0 < r.val - s.val := Nat.sub_pos_of_lt hrslt
      have hdlt : r.val - s.val < 2 * (n + 1) := by omega
      have hsumpos : 0 < r.val + s.val := by omega
      have hsumlt : r.val + s.val < 2 * (n + 1) := by omega
      have hdiff := zero_mode_sum n (r.val - s.val)
        hdpos hdlt
      have hsum := zero_mode_sum n (r.val + s.val)
        hsumpos hsumlt
      have htwice := zero_product_sum_twice n r s
      have hdiff' :
          (∑ j : Fin (n + 1),
            Real.cos (((r.val : Real) - (s.val : Real)) *
              zeroAngle n j)) = 0 := by
        convert hdiff using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        rw [Nat.cast_sub (le_of_lt hrslt)]
      have hsum' :
          (∑ j : Fin (n + 1),
            Real.cos (((r.val : Real) + (s.val : Real)) *
              zeroAngle n j)) = 0 := by
        convert hsum using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        norm_cast
      rw [hdiff', hsum', add_zero] at htwice
      linarith

/-- Diagonal in the first .22.7 Gram identity. -/
noncomputable def zeroGramDiagonal (n : Nat) :
    Fin (n + 1) -> Real :=
  fun i => if i.val = 0 then (n + 1 : Real) else (n + 1 : Real) / 2

/-- Matrix form of `C C^T=(n+1)diag(1,1/2,...,1/2)` for the actual
Chebyshev evaluation matrix at the zeros. -/
theorem zero_gram
    (n : Nat) :
    matMul (n + 1) (chebyshevNodeExtremaZeroMatrix n)
        (matTranspose (chebyshevNodeExtremaZeroMatrix n)) =
      diagMatrix (zeroGramDiagonal n) := by
  funext i j
  simp only [matMul, matTranspose]
  rw [zero_discrete_orthogonality]
  by_cases hij : i = j
  · subst j
    simp [diagMatrix, zeroGramDiagonal]
  · simp [diagMatrix, hij]

end ZeroOrthogonality

section ExtremaOrthogonality

/-- A nonzero DCT-I mode strictly below `2*n` has zero endpoint-weighted
sum. -/
lemma extrema_mode_sum
    (n k : Nat) (hn : 0 < n) (hk0 : 0 < k) (hk : k < 2 * n) :
    ∑ j : Fin (n + 1),
        endpointWeight n j.val *
          Real.cos ((k : Real) * extremaAngle n j) = 0 := by
  change (∑ j : Fin (n + 1),
      endpointWeight n j.val *
        Real.cos ((k : Real) *
          ((j.val : Real) * Real.pi / (n : Real)))) = 0
  rw [Fin.sum_univ_eq_sum_range
    (fun j : Nat => endpointWeight n j *
      Real.cos ((k : Real) *
        ((j : Real) * Real.pi / (n : Real)))) (n + 1)]
  convert endpoint_cos_sum_eq_zero n k hn hk0 hk using 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  ring

/-- The endpoint mode `2*n` is constant one and therefore has weighted sum
`n`. -/
lemma extrema_top_mode_sum
    (n : Nat) (hn : 0 < n) :
    ∑ j : Fin (n + 1),
        endpointWeight n j.val *
          Real.cos (((2 * n : Nat) : Real) *
            extremaAngle n j) = (n : Real) := by
  have hnR : (n : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  calc
    (∑ j : Fin (n + 1),
        endpointWeight n j.val *
          Real.cos (((2 * n : Nat) : Real) *
            extremaAngle n j)) =
        ∑ j : Fin (n + 1),
          endpointWeight n j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      have harg : ((2 * n : Nat) : Real) *
          extremaAngle n j =
          (j.val : Real) * (2 * Real.pi) := by
        rw [extremaAngle]
        push_cast
        field_simp
      rw [harg, Real.cos_nat_mul_two_pi, mul_one]
    _ = (Finset.range (n + 1)).sum
          (fun j => endpointWeight n j) := by
      rw [Fin.sum_univ_eq_sum_range]
    _ = (n : Real) := endpointWeight_sum_one n hn

/-- Product-to-sum identity for the endpoint-weighted DCT-I grid. -/
lemma extrema_product_sum_twice
    (n : Nat) (r s : Fin (n + 1)) :
    2 * (∑ j : Fin (n + 1),
        endpointWeight n j.val *
          (Real.cos ((r.val : Real) * extremaAngle n j) *
            Real.cos ((s.val : Real) * extremaAngle n j))) =
      (∑ j : Fin (n + 1),
        endpointWeight n j.val *
          Real.cos (((r.val : Real) - (s.val : Real)) *
            extremaAngle n j)) +
      (∑ j : Fin (n + 1),
        endpointWeight n j.val *
          Real.cos (((r.val : Real) + (s.val : Real)) *
            extremaAngle n j)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    2 * (endpointWeight n j.val *
        (Real.cos ((r.val : Real) * extremaAngle n j) *
          Real.cos ((s.val : Real) * extremaAngle n j))) =
        endpointWeight n j.val *
          (2 * Real.cos ((r.val : Real) * extremaAngle n j) *
            Real.cos ((s.val : Real) * extremaAngle n j)) := by
      ring
    _ = endpointWeight n j.val *
          (Real.cos (((r.val : Real) - (s.val : Real)) *
              extremaAngle n j) +
            Real.cos (((r.val : Real) + (s.val : Real)) *
              extremaAngle n j)) := by
      rw [Real.two_mul_cos_mul_cos, ← sub_mul, ← add_mul]
    _ = endpointWeight n j.val *
          Real.cos (((r.val : Real) - (s.val : Real)) *
            extremaAngle n j) +
        endpointWeight n j.val *
          Real.cos (((r.val : Real) + (s.val : Real)) *
            extremaAngle n j) := by ring

/-- A row index is an endpoint exactly when it is `0` or `n`. -/
def isEndpoint (n : Nat) (i : Fin (n + 1)) : Prop :=
  i.val = 0 ∨ i.val = n

instance isEndpoint_decidable (n : Nat)
    (i : Fin (n + 1)) :
    Decidable (isEndpoint n i) := by
  unfold isEndpoint
  infer_instance

set_option maxHeartbeats 800000 in
/-- 22.7, second discrete orthogonality identity, entrywise:
`sum_j D_j C_{rj} C_{sj}` is `n` on the two endpoint rows, `n/2` on
interior rows, and zero off diagonal. -/
theorem extrema_discrete_orthogonality
    (n : Nat) (hn : 0 < n) (r s : Fin (n + 1)) :
    ∑ j : Fin (n + 1),
        endpointWeight n j.val *
          (extremaMatrix n r j *
            extremaMatrix n s j) =
      if r = s then
        if isEndpoint n r then (n : Real) else (n : Real) / 2
      else 0 := by
  simp_rw [extremaMatrix_apply]
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left rfl]
    have htwice := extrema_product_sum_twice n r r
    have hzeroMode :
        (∑ j : Fin (n + 1),
          endpointWeight n j.val *
            Real.cos (((r.val : Real) - (r.val : Real)) *
              extremaAngle n j)) = (n : Real) := by
      simp only [sub_self, zero_mul, Real.cos_zero, mul_one]
      rw [Fin.sum_univ_eq_sum_range]
      exact endpointWeight_sum_one n hn
    rw [hzeroMode] at htwice
    by_cases hrend : isEndpoint n r
    · rw [ite_eq_left hrend]
      rcases hrend with hr0 | hrn
      · have hr : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr0
        subst r
        simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, mul_one,
          Fin.sum_univ_eq_sum_range] using
          endpointWeight_sum_one n hn
      · have hsumTop :
            (∑ j : Fin (n + 1),
              endpointWeight n j.val *
                Real.cos (((r.val : Real) + (r.val : Real)) *
                  extremaAngle n j)) = (n : Real) := by
          rw [hrn]
          convert extrema_top_mode_sum n hn using 1
          apply Finset.sum_congr rfl
          intro j hj
          congr 2
          norm_cast
          ring
        rw [hsumTop] at htwice
        linarith
    · rw [ite_eq_right hrend]
      have hr0 : 0 < r.val := by
        have : r.val ≠ 0 := fun h => hrend (Or.inl h)
        exact Nat.pos_of_ne_zero this
      have hrn : r.val < n := by
        have hrle : r.val ≤ n := Nat.le_of_lt_succ r.isLt
        exact lt_of_le_of_ne hrle (fun h => hrend (Or.inr h))
      have hmode := extrema_mode_sum n (2 * r.val) hn
        (Nat.mul_pos (by norm_num) hr0) (by omega)
      have hsumMode :
          (∑ j : Fin (n + 1),
            endpointWeight n j.val *
              Real.cos (((r.val : Real) + (r.val : Real)) *
                extremaAngle n j)) = 0 := by
        convert hmode using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 2
        norm_cast
        ring
      rw [hsumMode, add_zero] at htwice
      linarith
  · rw [ite_eq_right hrs]
    rcases lt_or_gt_of_ne (fun h => hrs (Fin.ext h)) with hrslt | hrslt
    · have hdpos : 0 < s.val - r.val := Nat.sub_pos_of_lt hrslt
      have hdlt : s.val - r.val < 2 * n := by omega
      have hsumpos : 0 < r.val + s.val := by omega
      have hsumlt : r.val + s.val < 2 * n := by omega
      have hdiff := extrema_mode_sum n (s.val - r.val)
        hn hdpos hdlt
      have hsum := extrema_mode_sum n (r.val + s.val)
        hn hsumpos hsumlt
      have htwice := extrema_product_sum_twice n r s
      have hdiff' :
          (∑ j : Fin (n + 1),
            endpointWeight n j.val *
              Real.cos (((r.val : Real) - (s.val : Real)) *
                extremaAngle n j)) = 0 := by
        rw [← hdiff]
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        rw [← Real.cos_neg]
        congr 1
        rw [Nat.cast_sub (le_of_lt hrslt)]
        ring
      have hsum' :
          (∑ j : Fin (n + 1),
            endpointWeight n j.val *
              Real.cos (((r.val : Real) + (s.val : Real)) *
                extremaAngle n j)) = 0 := by
        convert hsum using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 2
        norm_cast
      rw [hdiff', hsum', add_zero] at htwice
      linarith
    · have hdpos : 0 < r.val - s.val := Nat.sub_pos_of_lt hrslt
      have hdlt : r.val - s.val < 2 * n := by omega
      have hsumpos : 0 < r.val + s.val := by omega
      have hsumlt : r.val + s.val < 2 * n := by omega
      have hdiff := extrema_mode_sum n (r.val - s.val)
        hn hdpos hdlt
      have hsum := extrema_mode_sum n (r.val + s.val)
        hn hsumpos hsumlt
      have htwice := extrema_product_sum_twice n r s
      have hdiff' :
          (∑ j : Fin (n + 1),
            endpointWeight n j.val *
              Real.cos (((r.val : Real) - (s.val : Real)) *
                extremaAngle n j)) = 0 := by
        convert hdiff using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 2
        rw [Nat.cast_sub (le_of_lt hrslt)]
      have hsum' :
          (∑ j : Fin (n + 1),
            endpointWeight n j.val *
              Real.cos (((r.val : Real) + (s.val : Real)) *
                extremaAngle n j)) = 0 := by
        convert hsum using 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 2
        norm_cast
      rw [hdiff', hsum', add_zero] at htwice
      linarith

/-- The diagonal `D` from .22.7. -/
noncomputable def extremaD (n : Nat) :
    Fin (n + 1) -> Real :=
  fun i => endpointWeight n i.val

/-- The diagonal `(n/2)D^{-1}` in the weighted Gram identity. -/
noncomputable def extremaGramDiagonal (n : Nat) :
    Fin (n + 1) -> Real :=
  fun i => if isEndpoint n i then (n : Real) else (n : Real) / 2

/-- Matrix form of .22.7's identity
`C D C^T = (n/2) D^{-1}`. -/
theorem extrema_weighted_gram
    (n : Nat) (hn : 0 < n) :
    matMul (n + 1)
        (matMul (n + 1) (extremaMatrix n)
          (diagMatrix (extremaD n)))
        (matTranspose (extremaMatrix n)) =
      diagMatrix (extremaGramDiagonal n) := by
  funext i j
  simp only [matMul, matTranspose, diagMatrix]
  rw [show
      (∑ x : Fin (n + 1),
        (∑ x_1 : Fin (n + 1),
          extremaMatrix n i x_1 *
            (if x_1 = x then extremaD n x_1 else 0)) *
          extremaMatrix n j x) =
        ∑ x : Fin (n + 1),
          extremaD n x *
            (extremaMatrix n i x *
              extremaMatrix n j x) by
      apply Finset.sum_congr rfl
      intro x hx
      rw [show
        (∑ x_1 : Fin (n + 1),
          extremaMatrix n i x_1 *
            (if x_1 = x then extremaD n x_1 else 0)) =
          extremaMatrix n i x *
            extremaD n x by simp]
      ring]
  change (∑ x : Fin (n + 1),
      endpointWeight n x.val *
        (extremaMatrix n i x *
          extremaMatrix n j x)) = _
  rw [extrema_discrete_orthogonality n hn]
  by_cases hij : i = j
  · subst j
    simp [extremaGramDiagonal]
  · simp [hij]

end ExtremaOrthogonality

section OperatorNormHelpers

/-- Euclidean operator norm is submultiplicative in the repository's
`CMatrix` carrier. -/
lemma chebyshevNodeExtremaComplexMatrixOp2_mul_le {m n p : Nat}
    (A : CMatrix m n) (B : CMatrix n p) :
    complexMatrixOp2 (complexMatrixMul A B) ≤
      complexMatrixOp2 A * complexMatrixOp2 B := by
  rw [complexMatrixOp2_eq_norm_euclideanLin,
    complexMatrixOp2_eq_norm_euclideanLin,
    complexMatrixOp2_eq_norm_euclideanLin]
  have hmaps :
      (complexMatrixEuclideanLin (complexMatrixMul A B)).toContinuousLinearMap =
        (complexMatrixEuclideanLin A).toContinuousLinearMap.comp
          (complexMatrixEuclideanLin B).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    exact complexMatrixEuclideanLin_mul A B x
  rw [hmaps]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Real matrix product specialization of operator-norm
submultiplicativity. -/
lemma real_matMul_op2_le {N : Nat}
    (A B : Fin N -> Fin N -> Real) :
    complexMatrixOp2 (realRectToCMatrix (matMul N A B)) ≤
      complexMatrixOp2 (realRectToCMatrix A) *
        complexMatrixOp2 (realRectToCMatrix B) := by
  rw [realRectToCMatrix_matMul]
  exact chebyshevNodeExtremaComplexMatrixOp2_mul_le _ _

/-- Operator norm of a complexified real diagonal matrix is the sup norm of
its diagonal. -/
lemma real_diag_op2
    {N : Nat} (d : Fin N -> Real) :
    complexMatrixOp2 (realRectToCMatrix (diagMatrix d)) =
      ‖fun i : Fin N => ((d i : Real) : Complex)‖ := by
  rw [complexMatrixOp2]
  rw [← Matrix.l2_opNorm_def]
  have hdiag :
      (realRectToCMatrix (diagMatrix d) : Matrix (Fin N) (Fin N) Complex) =
        Matrix.diagonal (fun i : Fin N => ((d i : Real) : Complex)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [realRectToCMatrix, diagMatrix]
    · simp [realRectToCMatrix, diagMatrix, Matrix.diagonal, hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal]

/-- A pointwise nonnegative diagonal bounded by `c` has operator norm at
most `c`. -/
lemma real_diag_op2_le
    {N : Nat} (d : Fin N -> Real) (c : Real)
    (hc : 0 ≤ c) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ c) :
    complexMatrixOp2 (realRectToCMatrix (diagMatrix d)) ≤ c := by
  rw [real_diag_op2]
  apply (pi_norm_le_iff_of_nonneg hc).2
  intro i
  rw [complexNorm_ofReal_of_nonneg (hd0 i)]
  exact hd i

/-- If the preceding diagonal bound is attained at one coordinate, its
operator norm is exactly `c`. -/
lemma real_diag_op2_eq
    {N : Nat} (d : Fin N -> Real) (c : Real) (i0 : Fin N)
    (hc : 0 ≤ c) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, d i ≤ c)
    (hi0 : d i0 = c) :
    complexMatrixOp2 (realRectToCMatrix (diagMatrix d)) = c := by
  apply le_antisymm
  · exact real_diag_op2_le d c hc hd0 hd
  · rw [real_diag_op2]
    calc
      c = ‖(((d i0 : Real) : Complex))‖ := by
        rw [complexNorm_ofReal_of_nonneg (hd0 i0), hi0]
      _ ≤ ‖fun i : Fin N => ((d i : Real) : Complex)‖ :=
        norm_le_pi_norm (fun i : Fin N => ((d i : Real) : Complex)) i0

end OperatorNormHelpers

section ZeroConditionNumber

/-- Inverse diagonal of the first Gram matrix. -/
noncomputable def zeroGramInvDiagonal (n : Nat) :
    Fin (n + 1) -> Real :=
  fun i => if i.val = 0 then 1 / (n + 1 : Nat) else 2 / (n + 1 : Nat)

lemma zero_gram_diagonal_mul_inv
    (n : Nat) (i : Fin (n + 1)) :
    zeroGramDiagonal n i *
        zeroGramInvDiagonal n i = 1 := by
  by_cases hi : i.val = 0
  · simp [zeroGramDiagonal,
      zeroGramInvDiagonal, hi]
    field_simp
  · simp [zeroGramDiagonal,
      zeroGramInvDiagonal, hi]
    field_simp

/-- Explicit inverse obtained from `C C^T=G`: `C^{-1}=C^T G^{-1}`. -/
noncomputable def zeroInverse (n : Nat) :
    Fin (n + 1) -> Fin (n + 1) -> Real :=
  fun i j => chebyshevNodeExtremaZeroMatrix n j i *
    zeroGramInvDiagonal n j

/-- The explicit zero-grid inverse is a right inverse of the actual
Chebyshev--Vandermonde matrix. -/
theorem zero_isRightInverse (n : Nat) :
    IsRightInverse (n + 1) (chebyshevNodeExtremaZeroMatrix n)
      (zeroInverse n) := by
  intro i j
  simp only [zeroInverse]
  rw [show
      (∑ k : Fin (n + 1),
        chebyshevNodeExtremaZeroMatrix n i k *
          (chebyshevNodeExtremaZeroMatrix n j k *
            zeroGramInvDiagonal n j)) =
        (∑ k : Fin (n + 1),
          chebyshevNodeExtremaZeroMatrix n i k *
            chebyshevNodeExtremaZeroMatrix n j k) *
          zeroGramInvDiagonal n j by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring]
  rw [zero_discrete_orthogonality]
  by_cases hij : i = j
  · subst j
    simp only [ite_eq_left]
    exact zero_gram_diagonal_mul_inv n i
  · simp [hij]

/-- The explicit zero-grid inverse is two-sided. -/
theorem zero_isInverse (n : Nat) :
    IsInverse (n + 1) (chebyshevNodeExtremaZeroMatrix n)
      (zeroInverse n) :=
  ⟨isLeftInverse_of_isRightInverse _ _
      (zero_isRightInverse n),
    zero_isRightInverse n⟩

/-- The explicit inverse is the repository's canonical nonsingular inverse. -/
theorem zero_nonsingInv_eq (n : Nat) :
    nonsingInv (n + 1) (chebyshevNodeExtremaZeroMatrix n) =
      zeroInverse n :=
  nonsingInv_eq_of_isRightInverse _ _
    (zero_isRightInverse n)

/-- Gram identity for the explicit inverse, `C^{-T}C^{-1}=G^{-1}`. -/
theorem zero_inverse_gram (n : Nat) :
    matMul (n + 1) (matTranspose (zeroInverse n))
        (zeroInverse n) =
      diagMatrix (zeroGramInvDiagonal n) := by
  funext i j
  simp only [matMul, matTranspose, zeroInverse]
  rw [show
      (∑ x : Fin (n + 1),
        (chebyshevNodeExtremaZeroMatrix n i x *
          zeroGramInvDiagonal n i) *
        (chebyshevNodeExtremaZeroMatrix n j x *
          zeroGramInvDiagonal n j)) =
        zeroGramInvDiagonal n i *
          zeroGramInvDiagonal n j *
          (∑ x : Fin (n + 1),
            chebyshevNodeExtremaZeroMatrix n i x *
              chebyshevNodeExtremaZeroMatrix n j x) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring]
  rw [zero_discrete_orthogonality]
  by_cases hij : i = j
  · subst j
    simp only [ite_eq_left]
    rw [diagMatrix]
    simp only [ite_eq_left]
    change zeroGramInvDiagonal n i *
        zeroGramInvDiagonal n i *
          zeroGramDiagonal n i =
      zeroGramInvDiagonal n i
    have hrecip := zero_gram_diagonal_mul_inv n i
    calc
      zeroGramInvDiagonal n i *
          zeroGramInvDiagonal n i *
            zeroGramDiagonal n i =
          zeroGramInvDiagonal n i *
            (zeroGramDiagonal n i *
              zeroGramInvDiagonal n i) := by ring
      _ = zeroGramInvDiagonal n i := by rw [hrecip, mul_one]
  · simp [diagMatrix, hij]

/-- The zero-grid matrix has squared operator norm `n+1`. -/
theorem zero_op2_sq (n : Nat) :
    complexMatrixOp2 (realRectToCMatrix
        (chebyshevNodeExtremaZeroMatrix n)) ^ 2 = (n + 1 : Nat) := by
  have hgram :=
    complexMatrixOp2_realRectToCMatrix_mul_transpose_self_eq_sq
      (chebyshevNodeExtremaZeroMatrix n)
  rw [zero_gram] at hgram
  have hdiag :
      complexMatrixOp2
          (realRectToCMatrix
            (diagMatrix (zeroGramDiagonal n))) =
        (n + 1 : Nat) := by
    apply real_diag_op2_eq _ _
      (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
    · positivity
    · intro i
      by_cases hi : i.val = 0 <;>
        simp [zeroGramDiagonal, hi] <;> positivity
    · intro i
      by_cases hi : i.val = 0
      · simp [zeroGramDiagonal, hi]
      · simp [zeroGramDiagonal, hi]
        have hN : (0 : Real) ≤ (n : Real) + 1 := by positivity
        linarith
    · simp [zeroGramDiagonal]
  linarith

/-- For `n>=1`, the explicit inverse has squared operator norm
`2/(n+1)`. -/
theorem zero_inverse_op2_sq
    (n : Nat) (hn : 1 ≤ n) :
    complexMatrixOp2 (realRectToCMatrix
        (zeroInverse n)) ^ 2 =
      2 / (n + 1 : Nat) := by
  have hgram :=
    complexMatrixOp2_realRectToCMatrix_transpose_mul_self_eq_sq
      (zeroInverse n)
  rw [zero_inverse_gram] at hgram
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hdiag :
      complexMatrixOp2
          (realRectToCMatrix
            (diagMatrix (zeroGramInvDiagonal n))) =
        2 / (n + 1 : Nat) := by
    apply real_diag_op2_eq _ _ i1
    · positivity
    · intro i
      by_cases hi : i.val = 0 <;>
        simp [zeroGramInvDiagonal, hi] <;> positivity
    · intro i
      by_cases hi : i.val = 0
      · simp [zeroGramInvDiagonal, hi]
        have hinv : 0 ≤ ((n : Real) + 1)⁻¹ := by positivity
        rw [div_eq_mul_inv]
        nlinarith
      · simp [zeroGramInvDiagonal, hi]
    · simp [i1, zeroGramInvDiagonal]
  linarith

/-- Source-facing spectral condition number formed with a proved inverse. -/
noncomputable def condition2 {N : Nat}
    (A Ainv : Fin N -> Fin N -> Real) : Real :=
  complexMatrixOp2 (realRectToCMatrix A) *
    complexMatrixOp2 (realRectToCMatrix Ainv)

/--  with the source's actual nodes and canonical
inverse: `kappa_2(T)=sqrt 2` for zeros of `T_(n+1)`, on the honest nontrivial
domain `n>=1`. -/
theorem zeros_kappa2_eq_sqrt_two
    (n : Nat) (hn : 1 ≤ n) :
    condition2
        (chebyshevNodeExtremaZeroMatrix n)
        (nonsingInv (n + 1) (chebyshevNodeExtremaZeroMatrix n)) =
      Real.sqrt 2 := by
  rw [condition2,
    zero_nonsingInv_eq]
  apply (sq_eq_sq₀
    (mul_nonneg (complexMatrixOp2_nonneg _) (complexMatrixOp2_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [mul_pow, zero_op2_sq,
    zero_inverse_op2_sq n hn,
    Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
  have hN : ((n + 1 : Nat) : Real) ≠ 0 := by positivity
  field_simp

end ZeroConditionNumber

section ExtremaConditionNumber

/-- Square-root endpoint scaling `D^(1/2)`. -/
noncomputable def extremaSqrtD (n : Nat) :
    Fin (n + 1) -> Real :=
  fun i => if isEndpoint n i then
    1 / Real.sqrt 2 else 1

/-- Reciprocal square-root endpoint scaling `D^(-1/2)`. -/
noncomputable def extremaInvSqrtD (n : Nat) :
    Fin (n + 1) -> Real :=
  fun i => if isEndpoint n i then
    Real.sqrt 2 else 1

lemma extrema_sqrt_mul_invSqrt
    (n : Nat) (i : Fin (n + 1)) :
    extremaSqrtD n i *
        extremaInvSqrtD n i = 1 := by
  by_cases hi : isEndpoint n i
  · simp [extremaSqrtD,
      extremaInvSqrtD, hi,
      Real.sqrt_ne_zero'.mpr (by norm_num : (0 : Real) < 2)]
  · simp [extremaSqrtD,
      extremaInvSqrtD, hi]

lemma extrema_sqrtD_sq
    (n : Nat) (hn : 0 < n) (i : Fin (n + 1)) :
    extremaSqrtD n i ^ 2 =
      extremaD n i := by
  by_cases hi : isEndpoint n i
  · have hsqrt : Real.sqrt 2 ^ 2 = (2 : Real) :=
      Real.sq_sqrt (by norm_num)
    rcases hi with hi0 | hin
    · simp [extremaSqrtD, extremaD,
        isEndpoint, hi0,
        endpointWeight_zero n hn, hsqrt]
    · simp [extremaSqrtD, extremaD,
        isEndpoint, hin,
        endpointWeight_last n hn, hsqrt]
  · have hi0 : i.val ≠ 0 := fun h => hi (Or.inl h)
    have hin : i.val ≠ n := fun h => hi (Or.inr h)
    simp [extremaSqrtD, extremaD,
      hi, endpointWeight_interior n i.val hi0 hin]

/-- The scaled matrix `B=C D^(1/2)` from .22.7. -/
noncomputable def extremaB (n : Nat) :
    Fin (n + 1) -> Fin (n + 1) -> Real :=
  fun i j => extremaMatrix n i j *
    extremaSqrtD n j

/-- `B B^T=(n/2)D^{-1}` for the actual scaled Chebyshev matrix. -/
theorem extrema_B_gram
    (n : Nat) (hn : 0 < n) :
    matMul (n + 1) (extremaB n)
        (matTranspose (extremaB n)) =
      diagMatrix (extremaGramDiagonal n) := by
  funext i j
  simp only [matMul, matTranspose, extremaB]
  rw [show
      (∑ x : Fin (n + 1),
        (extremaMatrix n i x *
          extremaSqrtD n x) *
        (extremaMatrix n j x *
          extremaSqrtD n x)) =
        ∑ x : Fin (n + 1),
          extremaD n x *
            (extremaMatrix n i x *
              extremaMatrix n j x) by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← extrema_sqrtD_sq n hn x]
      ring]
  change (∑ x : Fin (n + 1),
      endpointWeight n x.val *
        (extremaMatrix n i x *
          extremaMatrix n j x)) = _
  rw [extrema_discrete_orthogonality n hn]
  by_cases hij : i = j
  · subst j
    simp [diagMatrix, extremaGramDiagonal]
  · simp [diagMatrix, hij]

/-- Inverse of the scaled Gram diagonal. -/
noncomputable def extremaGramInvDiagonal (n : Nat) :
    Fin (n + 1) -> Real :=
  fun i => if isEndpoint n i then
    1 / (n : Real) else 2 / (n : Real)

lemma extrema_gram_diagonal_mul_inv
    (n : Nat) (hn : 0 < n) (i : Fin (n + 1)) :
    extremaGramDiagonal n i *
        extremaGramInvDiagonal n i = 1 := by
  have hnR : (n : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  by_cases hi : isEndpoint n i
  · simp [extremaGramDiagonal,
      extremaGramInvDiagonal, hi, hnR]
  · simp [extremaGramDiagonal,
      extremaGramInvDiagonal, hi, hnR]

/-- Explicit inverse of `B`, namely `B^T ((n/2)D^{-1})^{-1}`. -/
noncomputable def extremaBInverse (n : Nat) :
    Fin (n + 1) -> Fin (n + 1) -> Real :=
  fun i j => extremaB n j i *
    extremaGramInvDiagonal n j

theorem extrema_B_isRightInverse
    (n : Nat) (hn : 0 < n) :
    IsRightInverse (n + 1) (extremaB n)
      (extremaBInverse n) := by
  intro i j
  simp only [extremaBInverse]
  rw [show
      (∑ k : Fin (n + 1),
        extremaB n i k *
          (extremaB n j k *
            extremaGramInvDiagonal n j)) =
        (∑ k : Fin (n + 1),
          extremaB n i k *
            extremaB n j k) *
          extremaGramInvDiagonal n j by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring]
  have hentry := congrFun
    (congrFun (extrema_B_gram n hn) i) j
  simp only [matMul, matTranspose] at hentry
  rw [hentry]
  by_cases hij : i = j
  · subst j
    simp only [diagMatrix, ite_eq_left]
    exact extrema_gram_diagonal_mul_inv n hn i
  · simp [diagMatrix, hij]

/-- The source matrix inverse `C^{-1}=D^(1/2) B^{-1}`. -/
noncomputable def extremaInverse (n : Nat) :
    Fin (n + 1) -> Fin (n + 1) -> Real :=
  fun i j => extremaSqrtD n i *
    extremaBInverse n i j

/-- The constructed inverse is a right inverse of the actual extrema-grid
Chebyshev--Vandermonde matrix. -/
theorem extrema_isRightInverse
    (n : Nat) (hn : 0 < n) :
    IsRightInverse (n + 1) (extremaMatrix n)
      (extremaInverse n) := by
  intro i j
  simp only [extremaInverse]
  rw [show
      (∑ k : Fin (n + 1),
        extremaMatrix n i k *
          (extremaSqrtD n k *
            extremaBInverse n k j)) =
        ∑ k : Fin (n + 1),
          extremaB n i k *
            extremaBInverse n k j by
      apply Finset.sum_congr rfl
      intro k hk
      simp [extremaB]
      ring]
  exact extrema_B_isRightInverse n hn i j

/-- The extrema-grid inverse is two-sided. -/
theorem extrema_isInverse
    (n : Nat) (hn : 0 < n) :
    IsInverse (n + 1) (extremaMatrix n)
      (extremaInverse n) :=
  ⟨isLeftInverse_of_isRightInverse _ _
      (extrema_isRightInverse n hn),
    extrema_isRightInverse n hn⟩

/-- Canonical-inverse identification for the extrema grid. -/
theorem extrema_nonsingInv_eq
    (n : Nat) (hn : 0 < n) :
    nonsingInv (n + 1) (extremaMatrix n) =
      extremaInverse n :=
  nonsingInv_eq_of_isRightInverse _ _
    (extrema_isRightInverse n hn)

/-- Gram matrix of `B^{-1}`. -/
theorem extrema_B_inverse_gram
    (n : Nat) (hn : 0 < n) :
    matMul (n + 1) (matTranspose (extremaBInverse n))
        (extremaBInverse n) =
      diagMatrix (extremaGramInvDiagonal n) := by
  funext i j
  simp only [matMul, matTranspose, extremaBInverse]
  rw [show
      (∑ x : Fin (n + 1),
        (extremaB n i x *
          extremaGramInvDiagonal n i) *
        (extremaB n j x *
          extremaGramInvDiagonal n j)) =
        extremaGramInvDiagonal n i *
          extremaGramInvDiagonal n j *
          (∑ x : Fin (n + 1),
            extremaB n i x *
              extremaB n j x) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring]
  have hentry := congrFun
    (congrFun (extrema_B_gram n hn) i) j
  simp only [matMul, matTranspose] at hentry
  rw [hentry]
  by_cases hij : i = j
  · subst j
    simp only [diagMatrix, ite_eq_left]
    change extremaGramInvDiagonal n i *
        extremaGramInvDiagonal n i *
          extremaGramDiagonal n i =
      extremaGramInvDiagonal n i
    have hrecip :=
      extrema_gram_diagonal_mul_inv n hn i
    calc
      extremaGramInvDiagonal n i *
          extremaGramInvDiagonal n i *
            extremaGramDiagonal n i =
          extremaGramInvDiagonal n i *
            (extremaGramDiagonal n i *
              extremaGramInvDiagonal n i) := by ring
      _ = extremaGramInvDiagonal n i := by
        rw [hrecip, mul_one]
  · simp [diagMatrix, hij]

/-- The scaled matrix `B` has squared operator norm `n`. -/
theorem extrema_B_op2_sq
    (n : Nat) (hn : 0 < n) :
    complexMatrixOp2 (realRectToCMatrix
        (extremaB n)) ^ 2 = (n : Real) := by
  have hgram :=
    complexMatrixOp2_realRectToCMatrix_mul_transpose_self_eq_sq
      (extremaB n)
  rw [extrema_B_gram n hn] at hgram
  have hdiag :
      complexMatrixOp2
          (realRectToCMatrix
            (diagMatrix (extremaGramDiagonal n))) =
        (n : Real) := by
    apply real_diag_op2_eq _ _
      (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
    · positivity
    · intro i
      by_cases hi : isEndpoint n i <;>
        simp [extremaGramDiagonal, hi]
      positivity
    · intro i
      by_cases hi : isEndpoint n i
      · simp [extremaGramDiagonal, hi]
      · simp [extremaGramDiagonal, hi]
    · simp [extremaGramDiagonal,
        isEndpoint]
  linarith

/-- The scaled inverse has squared operator norm at most `2/n`.  For `n=1`
this is deliberately an upper bound (there is no interior row), which is all
the source's final `kappa_2(C)<=2` proof needs. -/
theorem extrema_B_inverse_op2_sq_le
    (n : Nat) (hn : 0 < n) :
    complexMatrixOp2 (realRectToCMatrix
        (extremaBInverse n)) ^ 2 ≤
      2 / (n : Real) := by
  have hgram :=
    complexMatrixOp2_realRectToCMatrix_transpose_mul_self_eq_sq
      (extremaBInverse n)
  rw [extrema_B_inverse_gram n hn] at hgram
  rw [← hgram]
  apply real_diag_op2_le
  · positivity
  · intro i
    by_cases hi : isEndpoint n i <;>
      simp [extremaGramInvDiagonal, hi]
    positivity
  · intro i
    by_cases hi : isEndpoint n i
    · simp [extremaGramInvDiagonal, hi]
      have hinv : 0 ≤ ((n : Real))⁻¹ := by positivity
      rw [div_eq_mul_inv]
      nlinarith
    · simp [extremaGramInvDiagonal, hi]

/-- `C=B D^(-1/2)` entrywise. -/
theorem extrema_factor_C
    (n : Nat) :
    extremaMatrix n =
      matMul (n + 1) (extremaB n)
        (diagMatrix (extremaInvSqrtD n)) := by
  funext i j
  rw [matMul_diagMatrix_right]
  unfold extremaB
  rw [mul_assoc, extrema_sqrt_mul_invSqrt]
  ring

/-- `C^{-1}=D^(1/2)B^{-1}` entrywise. -/
theorem extrema_factor_inverse
    (n : Nat) :
    extremaInverse n =
      matMul (n + 1) (diagMatrix (extremaSqrtD n))
        (extremaBInverse n) := by
  funext i j
  rw [matMul_diagMatrix_left]
  rfl

lemma extrema_sqrtD_op2_le_one
    (n : Nat) :
    complexMatrixOp2 (realRectToCMatrix
        (diagMatrix (extremaSqrtD n))) ≤ 1 := by
  apply real_diag_op2_le
  · norm_num
  · intro i
    simp [extremaSqrtD]
    split_ifs <;> positivity
  · intro i
    simp [extremaSqrtD]
    split_ifs
    · have hsqrt : (1 : Real) ≤ Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2),
          Real.sqrt_nonneg 2]
      have hinv := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 1) hsqrt
      norm_num at hinv
      exact hinv
    · exact le_rfl

lemma extrema_invSqrtD_op2_eq_sqrt_two
    (n : Nat) :
    complexMatrixOp2 (realRectToCMatrix
        (diagMatrix (extremaInvSqrtD n))) =
      Real.sqrt 2 := by
  apply real_diag_op2_eq _ _
    (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
  · positivity
  · intro i
    simp [extremaInvSqrtD]
    split_ifs <;> positivity
  · intro i
    simp [extremaInvSqrtD]
    split_ifs
    · exact le_rfl
    · nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2),
        Real.sqrt_nonneg 2]
  · simp [extremaInvSqrtD,
      isEndpoint]

/--  with actual extrema nodes and the canonical
inverse: `kappa_2(T)<=2` for every `n>=1`. -/
theorem extrema_kappa2_le_two
    (n : Nat) (hn : 0 < n) :
    condition2
        (extremaMatrix n)
        (nonsingInv (n + 1) (extremaMatrix n)) ≤ 2 := by
  rw [condition2,
    extrema_nonsingInv_eq n hn]
  let bnorm := complexMatrixOp2
    (realRectToCMatrix (extremaB n))
  let binvnorm := complexMatrixOp2
    (realRectToCMatrix (extremaBInverse n))
  have hb_sq : bnorm ^ 2 = (n : Real) := by
    exact extrema_B_op2_sq n hn
  have hbinv_sq : binvnorm ^ 2 ≤ 2 / (n : Real) := by
    exact extrema_B_inverse_op2_sq_le n hn
  have hb0 : 0 ≤ bnorm := complexMatrixOp2_nonneg _
  have hbinv0 : 0 ≤ binvnorm := complexMatrixOp2_nonneg _
  have hpair : bnorm * binvnorm ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (mul_nonneg hb0 hbinv0) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, hb_sq, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
    have hnR : (0 : Real) < (n : Real) := by exact_mod_cast hn
    calc
      (n : Real) * binvnorm ^ 2 ≤ (n : Real) * (2 / (n : Real)) :=
        mul_le_mul_of_nonneg_left hbinv_sq hnR.le
      _ = 2 := by field_simp
  have hC :
      complexMatrixOp2
          (realRectToCMatrix (extremaMatrix n)) ≤
        bnorm * Real.sqrt 2 := by
    rw [extrema_factor_C]
    calc
      complexMatrixOp2
          (realRectToCMatrix
            (matMul (n + 1) (extremaB n)
              (diagMatrix (extremaInvSqrtD n)))) ≤
          bnorm * complexMatrixOp2
            (realRectToCMatrix
              (diagMatrix (extremaInvSqrtD n))) :=
        real_matMul_op2_le _ _
      _ = bnorm * Real.sqrt 2 := by
        rw [extrema_invSqrtD_op2_eq_sqrt_two]
  have hCinv :
      complexMatrixOp2
          (realRectToCMatrix (extremaInverse n)) ≤
        binvnorm := by
    rw [extrema_factor_inverse]
    calc
      complexMatrixOp2
          (realRectToCMatrix
            (matMul (n + 1)
              (diagMatrix (extremaSqrtD n))
              (extremaBInverse n))) ≤
          complexMatrixOp2
              (realRectToCMatrix
                (diagMatrix (extremaSqrtD n))) *
            binvnorm := real_matMul_op2_le _ _
      _ ≤ 1 * binvnorm :=
        mul_le_mul_of_nonneg_right
          (extrema_sqrtD_op2_le_one n) hbinv0
      _ = binvnorm := one_mul _
  calc
    complexMatrixOp2
        (realRectToCMatrix (extremaMatrix n)) *
      complexMatrixOp2
        (realRectToCMatrix (extremaInverse n)) ≤
        (bnorm * Real.sqrt 2) * binvnorm :=
      mul_le_mul hC hCinv (complexMatrixOp2_nonneg _)
        (mul_nonneg hb0 (Real.sqrt_nonneg _))
    _ = Real.sqrt 2 * (bnorm * binvnorm) := by ring
    _ ≤ Real.sqrt 2 * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hpair (Real.sqrt_nonneg _)
    _ = 2 := Real.mul_self_sqrt (by norm_num)

end ExtremaConditionNumber

end NumStability
