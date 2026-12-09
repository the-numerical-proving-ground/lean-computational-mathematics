import Mathlib.Data.Nat.Factorization.Basic
import ComputationalMathematics.Analysis.FloatingPointArithmetic.NearestRoundingError

/-!
# ReciprocalProductThreshold Basic

Canonical destination for material split out of
`NumStability.Analysis.` by wave W12 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

noncomputable section

namespace NumStability

namespace FloatingPointFormat

def reciprocalProductThreshold_candidateJ : ℕ := 257736490

def reciprocalProductThreshold_candidateX : ℝ :=
  (1 : ℝ) + (reciprocalProductThreshold_candidateJ : ℝ) * (2 : ℝ) ^ (-52 : ℤ)

def reciprocalProductThreshold_predecessorJ : ℕ := 257736489

def reciprocalProductThreshold_predecessorX : ℝ :=
  (1 : ℝ) + (reciprocalProductThreshold_predecessorJ : ℝ) * (2 : ℝ) ^ (-52 : ℤ)

/-- Source family for the problem: `x_j = 1 + j*eps` with
`eps = 2^-52`. -/
def reciprocalProductThreshold_sourceX (j : ℕ) : ℝ :=
  (1 : ℝ) + (j : ℝ) * (2 : ℝ) ^ (-52 : ℤ)

/-- Exact product formed after the rounded reciprocal in 's
source-family computation. -/
def reciprocalProductThreshold_sourceProduct (j : ℕ) : ℝ :=
  reciprocalProductThreshold_sourceX j *
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
      (1 : ℝ) (reciprocalProductThreshold_sourceX j)

def reciprocalProductThreshold_reciprocalCellQuotient (j : ℕ) : ℕ :=
  (2 ^ 105 : ℕ) / (2 ^ 52 + j)

def reciprocalProductThreshold_quadraticRemainderQuotient (j : ℕ) : ℕ :=
  (2 * j * j) / (2 ^ 52 + j)

theorem reciprocalProductThreshold_quadraticRemainderQuotient_le_29_of_lt_candidateJ
    {j : ℕ} (hj : j < reciprocalProductThreshold_candidateJ) :
    reciprocalProductThreshold_quadraticRemainderQuotient j ≤ 29 := by
  rw [reciprocalProductThreshold_quadraticRemainderQuotient]
  have hnpos : 0 < 2 ^ 52 + j := by
    positivity
  have hlt : (2 * j * j) / (2 ^ 52 + j) < 30 := by
    exact (Nat.div_lt_iff_lt_mul hnpos).2 (by
      have hj' : j < 257736490 := by
        simpa [reciprocalProductThreshold_candidateJ] using hj
      norm_num at hj' ⊢
      nlinarith)
  omega

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_remainder_eq_quadratic_remainder_of_lt_candidateJ
    {j : ℕ} (hj : j < reciprocalProductThreshold_candidateJ) :
    (2 ^ 105 : ℕ) % (2 ^ 52 + j) = (2 * j * j) % (2 ^ 52 + j) := by
  have hA :
      (2 ^ 105 : ℕ) = (2 * j * j) + (2 ^ 53 - 2 * j) * (2 ^ 52 + j) := by
    have hj' : j < 257736490 := by
      simpa [reciprocalProductThreshold_candidateJ] using hj
    have hjB : 2 * j ≤ 2 ^ 53 := by
      norm_num at hj' ⊢
      omega
    nlinarith [Nat.sub_add_cancel hjB]
  rw [hA]
  simp [Nat.add_mul_mod_self_left, Nat.mul_comm]

theorem reciprocalProductThreshold_reciprocalCellQuotient_normalizedMantissas_of_pos_lt_candidateJ
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j) ∧
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j + 1) := by
  have hnpos : 0 < 2 ^ 52 + j := by
    positivity
  have hqlo : 2 ^ 52 ≤ reciprocalProductThreshold_reciprocalCellQuotient j := by
    rw [reciprocalProductThreshold_reciprocalCellQuotient]
    exact (Nat.le_div_iff_mul_le hnpos).2 (by
      have hj' : j < 257736490 := by
        simpa [reciprocalProductThreshold_candidateJ] using hj
      norm_num at hj' ⊢
      omega)
  have hqsucc_hi : reciprocalProductThreshold_reciprocalCellQuotient j + 1 < 2 ^ 53 := by
    rw [reciprocalProductThreshold_reciprocalCellQuotient]
    have hq_lt : (2 ^ 105 : ℕ) / (2 ^ 52 + j) < 2 ^ 53 - 1 := by
      exact (Nat.div_lt_iff_lt_mul hnpos).2 (by
        norm_num at hjpos ⊢
        omega)
    omega
  have hqhi : reciprocalProductThreshold_reciprocalCellQuotient j < 2 ^ 53 := by
    omega
  constructor
  · constructor
    · simpa [ieeeDoubleFormat, minNormalMantissa] using hqlo
    · simpa [ieeeDoubleFormat, mantissaInRange] using hqhi
  · constructor
    · have : 2 ^ 52 ≤ reciprocalProductThreshold_reciprocalCellQuotient j + 1 := by
        omega
      simpa [ieeeDoubleFormat, minNormalMantissa] using this
    · simpa [ieeeDoubleFormat, mantissaInRange] using hqsucc_hi

theorem reciprocalProductThreshold_sourceX_eq_scaled (j : ℕ) :
    reciprocalProductThreshold_sourceX j =
      ((2 ^ 52 + j : ℕ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
  unfold reciprocalProductThreshold_sourceX
  norm_num [zpow_neg]
  ring

theorem reciprocalProductThreshold_sourceX_candidateJ :
    reciprocalProductThreshold_sourceX reciprocalProductThreshold_candidateJ =
      reciprocalProductThreshold_candidateX := rfl

theorem reciprocalProductThreshold_sourceX_predecessorJ :
    reciprocalProductThreshold_sourceX reciprocalProductThreshold_predecessorJ =
      reciprocalProductThreshold_predecessorX := rfl

theorem reciprocalProductThreshold_predecessorJ_succ_eq_candidateJ :
    reciprocalProductThreshold_predecessorJ + 1 = reciprocalProductThreshold_candidateJ := by
  norm_num [reciprocalProductThreshold_predecessorJ, reciprocalProductThreshold_candidateJ]

theorem reciprocalProductThreshold_candidateX_sub_predecessorX_eq_ulp :
    reciprocalProductThreshold_candidateX - reciprocalProductThreshold_predecessorX =
      (2 : ℝ) ^ (-52 : ℤ) := by
  norm_num [reciprocalProductThreshold_candidateX, reciprocalProductThreshold_predecessorX,
    reciprocalProductThreshold_candidateJ, reciprocalProductThreshold_predecessorJ, zpow_neg]

theorem reciprocalProductThreshold_predecessorX_add_ulp_eq_candidateX :
    reciprocalProductThreshold_predecessorX + (2 : ℝ) ^ (-52 : ℤ) =
      reciprocalProductThreshold_candidateX := by
  norm_num [reciprocalProductThreshold_candidateX, reciprocalProductThreshold_predecessorX,
    reciprocalProductThreshold_candidateJ, reciprocalProductThreshold_predecessorJ, zpow_neg]

theorem reciprocalProductThreshold_sourceX_le_sourceX {j k : ℕ} (hjk : j ≤ k) :
    reciprocalProductThreshold_sourceX j ≤ reciprocalProductThreshold_sourceX k := by
  have hcast : (j : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hjk
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (-52 : ℤ) := by
    positivity
  unfold reciprocalProductThreshold_sourceX
  have hmul := mul_le_mul_of_nonneg_right hcast hpow_nonneg
  linarith

theorem reciprocalProductThreshold_sourceX_le_predecessorX_of_lt_candidateJ {j : ℕ}
    (hj : j < reciprocalProductThreshold_candidateJ) :
    reciprocalProductThreshold_sourceX j ≤ reciprocalProductThreshold_predecessorX := by
  have hsucc :
      reciprocalProductThreshold_candidateJ = reciprocalProductThreshold_predecessorJ + 1 := by
    rw [← reciprocalProductThreshold_predecessorJ_succ_eq_candidateJ]
  rw [hsucc] at hj
  have hjpred : j ≤ reciprocalProductThreshold_predecessorJ := Nat.lt_succ_iff.mp hj
  have hmono := reciprocalProductThreshold_sourceX_le_sourceX hjpred
  simpa [reciprocalProductThreshold_sourceX_predecessorJ] using hmono

theorem reciprocalProductThreshold_sourceX_lt_candidateX_of_lt_candidateJ {j : ℕ}
    (hj : j < reciprocalProductThreshold_candidateJ) :
    reciprocalProductThreshold_sourceX j < reciprocalProductThreshold_candidateX := by
  have hle := reciprocalProductThreshold_sourceX_le_predecessorX_of_lt_candidateJ hj
  have hlt : reciprocalProductThreshold_predecessorX < reciprocalProductThreshold_candidateX := by
    norm_num [reciprocalProductThreshold_predecessorX, reciprocalProductThreshold_candidateX,
      reciprocalProductThreshold_predecessorJ, reciprocalProductThreshold_candidateJ, zpow_neg]
  exact lt_of_le_of_lt hle hlt

theorem reciprocalProductThreshold_sourceX_finiteSystem_of_lt_two_pow_52 {j : ℕ}
    (hj : j < 2 ^ 52) :
    ieeeDoubleFormat.finiteSystem (reciprocalProductThreshold_sourceX j) := by
  refine Or.inr (Or.inl ?_)
  refine ⟨false, 2 ^ 52 + j, (1 : ℤ), ?_, ?_, ?_⟩
  · constructor
    · norm_num [ieeeDoubleFormat, minNormalMantissa]
    · have hj' : j < 4503599627370496 := by
        simpa using hj
      norm_num [ieeeDoubleFormat, mantissaInRange]
      omega
  · norm_num [ieeeDoubleFormat, exponentInRange]
  · unfold reciprocalProductThreshold_sourceX
    norm_num [ieeeDoubleFormat, normalizedValue, signValue, betaR, zpow_neg]
    ring

theorem reciprocalProductThreshold_sourceX_finiteSystem_of_lt_candidateJ {j : ℕ}
    (hj : j < reciprocalProductThreshold_candidateJ) :
    ieeeDoubleFormat.finiteSystem (reciprocalProductThreshold_sourceX j) := by
  exact reciprocalProductThreshold_sourceX_finiteSystem_of_lt_two_pow_52 (by
    have hj' : j < 257736490 := by
      simpa [reciprocalProductThreshold_candidateJ] using hj
    norm_num
    omega)

theorem reciprocalProductThreshold_candidateX_eq_scaled :
    reciprocalProductThreshold_candidateX =
      (4503599885106986 : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
  norm_num [reciprocalProductThreshold_candidateX, reciprocalProductThreshold_candidateJ, zpow_neg]

theorem reciprocalProductThreshold_candidateX_finiteSystem :
    ieeeDoubleFormat.finiteSystem reciprocalProductThreshold_candidateX := by
  refine Or.inr (Or.inl ?_)
  refine ⟨false, 4503599885106986, (1 : ℤ), ?_, ?_, ?_⟩
  · norm_num [ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  · norm_num [ieeeDoubleFormat, exponentInRange]
  · rw [reciprocalProductThreshold_candidateX_eq_scaled]
    norm_num [ieeeDoubleFormat, normalizedValue, signValue, betaR, zpow_neg]

theorem reciprocalProductThreshold_candidateX_between_one_two :
    (1 : ℝ) < reciprocalProductThreshold_candidateX ∧
      reciprocalProductThreshold_candidateX < (2 : ℝ) := by
  norm_num [reciprocalProductThreshold_candidateX, reciprocalProductThreshold_candidateJ, zpow_neg]

theorem reciprocalProductThreshold_sourceX_between_one_two_of_pos_lt_candidateJ {j : ℕ}
    (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    (1 : ℝ) < reciprocalProductThreshold_sourceX j ∧
      reciprocalProductThreshold_sourceX j < (2 : ℝ) := by
  constructor
  · unfold reciprocalProductThreshold_sourceX
    have hjpos_real : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast hjpos
    have hpow_pos : 0 < (2 : ℝ) ^ (-52 : ℤ) := by
      positivity
    nlinarith [mul_pos hjpos_real hpow_pos]
  · exact lt_trans (reciprocalProductThreshold_sourceX_lt_candidateX_of_lt_candidateJ hj)
      reciprocalProductThreshold_candidateX_between_one_two.2

set_option maxRecDepth 1200 in
theorem reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_scaled_interval
    {j k : ℕ}
    (hlo :
      (k : ℝ) * ((2 ^ 52 + j : ℕ) : ℝ) < (2 : ℝ) ^ (105 : ℕ))
    (hhi :
      (2 : ℝ) ^ (105 : ℕ) <
        ((k + 1 : ℕ) : ℝ) * ((2 ^ 52 + j : ℕ) : ℝ)) :
    (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) <
        (1 : ℝ) / reciprocalProductThreshold_sourceX j ∧
      (1 : ℝ) / reciprocalProductThreshold_sourceX j <
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  let n : ℝ := ((2 ^ 52 + j : ℕ) : ℝ)
  have hnpos : 0 < n := by
    positivity
  have hsource :
      reciprocalProductThreshold_sourceX j = n * (2 : ℝ) ^ (-52 : ℤ) := by
    simpa [n] using reciprocalProductThreshold_sourceX_eq_scaled j
  have hrecip :
      (1 : ℝ) / reciprocalProductThreshold_sourceX j = (2 : ℝ) ^ (52 : ℕ) / n := by
    rw [hsource]
    field_simp [hnpos.ne']
  constructor
  · have hdiv : (k : ℝ) < (2 : ℝ) ^ (105 : ℕ) / n := by
      exact (lt_div_iff₀ hnpos).2 (by simpa [n] using hlo)
    have hscaled :
        (k : ℝ) / (2 : ℝ) ^ (53 : ℕ) <
          ((2 : ℝ) ^ (105 : ℕ) / n) / (2 : ℝ) ^ (53 : ℕ) := by
      exact div_lt_div_of_pos_right hdiv (by positivity)
    rw [hrecip]
    calc
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
          = (k : ℝ) / (2 : ℝ) ^ (53 : ℕ) := by
            rw [zpow_neg, div_eq_mul_inv]
            rfl
      _ < ((2 : ℝ) ^ (105 : ℕ) / n) / (2 : ℝ) ^ (53 : ℕ) := hscaled
      _ = (2 : ℝ) ^ (52 : ℕ) / n := by
            field_simp [hnpos.ne']
  · have hdiv : (2 : ℝ) ^ (105 : ℕ) / n < ((k + 1 : ℕ) : ℝ) := by
      exact (div_lt_iff₀ hnpos).2 (by simpa [n] using hhi)
    have hscaled :
        ((2 : ℝ) ^ (105 : ℕ) / n) / (2 : ℝ) ^ (53 : ℕ) <
          ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (53 : ℕ) := by
      exact div_lt_div_of_pos_right hdiv (by positivity)
    rw [hrecip]
    calc
      (2 : ℝ) ^ (52 : ℕ) / n
          = ((2 : ℝ) ^ (105 : ℕ) / n) / (2 : ℝ) ^ (53 : ℕ) := by
            field_simp [hnpos.ne']
      _ < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (53 : ℕ) := hscaled
      _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
            rw [zpow_neg, div_eq_mul_inv]
            rfl

theorem reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_nat_scaled_interval
    {j k : ℕ}
    (hlo : k * (2 ^ 52 + j) < (2 ^ 105 : ℕ))
    (hhi : (2 ^ 105 : ℕ) < (k + 1) * (2 ^ 52 + j)) :
    (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) <
        (1 : ℝ) / reciprocalProductThreshold_sourceX j ∧
      (1 : ℝ) / reciprocalProductThreshold_sourceX j <
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  refine reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_scaled_interval
    (j := j) (k := k) ?_ ?_
  · have hloR :
        (((k * (2 ^ 52 + j) : ℕ) : ℝ) < ((2 ^ 105 : ℕ) : ℝ)) := by
      exact_mod_cast hlo
    norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hloR ⊢
    exact hloR
  · have hhiR :
        (((2 ^ 105 : ℕ) : ℝ) <
          (((k + 1) * (2 ^ 52 + j) : ℕ) : ℝ)) := by
      exact_mod_cast hhi
    norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hhiR ⊢
    exact hhiR

theorem reciprocalProductThreshold_reciprocalCellQuotient_nat_scaled_interval
    {j : ℕ}
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0) :
    reciprocalProductThreshold_reciprocalCellQuotient j * (2 ^ 52 + j) <
        (2 ^ 105 : ℕ) ∧
      (2 ^ 105 : ℕ) <
        (reciprocalProductThreshold_reciprocalCellQuotient j + 1) * (2 ^ 52 + j) := by
  let n := 2 ^ 52 + j
  let a := (2 ^ 105 : ℕ)
  have hnpos : 0 < n := by
    positivity
  have hle : a / n * n ≤ a := Nat.div_mul_le_self a n
  have hlt_lower : a / n * n < a := by
    exact Nat.lt_of_le_of_ne hle (by
      intro heq
      have hdivmod : n * (a / n) + a % n = a := Nat.div_add_mod a n
      have heq' : n * (a / n) = a := by
        simpa [Nat.mul_comm] using heq
      have hmod_zero : a % n = 0 := by
        omega
      exact hrem (by simpa [a, n] using hmod_zero))
  have hlt_upper : a < (a / n + 1) * n := by
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a / n)) hnpos
  simpa [reciprocalProductThreshold_reciprocalCellQuotient, a, n] using
    And.intro hlt_lower hlt_upper

theorem reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_quotient_remainder
    {j : ℕ}
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0) :
    (reciprocalProductThreshold_reciprocalCellQuotient j : ℝ) *
        (2 : ℝ) ^ (-53 : ℤ) <
        (1 : ℝ) / reciprocalProductThreshold_sourceX j ∧
      (1 : ℝ) / reciprocalProductThreshold_sourceX j <
        ((reciprocalProductThreshold_reciprocalCellQuotient j + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-53 : ℤ) := by
  rcases reciprocalProductThreshold_reciprocalCellQuotient_nat_scaled_interval
      (j := j) hrem with ⟨hlo, hhi⟩
  exact
    reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_nat_scaled_interval
      (j := j) (k := reciprocalProductThreshold_reciprocalCellQuotient j) hlo hhi

set_option maxRecDepth 1200 in
theorem reciprocalProductThreshold_sourceX_reciprocal_left_closer_of_scaled_midpoint
    {j k : ℕ}
    (hstrict :
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) <
          (1 : ℝ) / reciprocalProductThreshold_sourceX j ∧
        (1 : ℝ) / reciprocalProductThreshold_sourceX j <
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hmid : (2 ^ 106 : ℕ) < (2 * k + 1) * (2 ^ 52 + j)) :
    |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)| <
      |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)| := by
  let n : ℝ := ((2 ^ 52 + j : ℕ) : ℝ)
  have hnpos : 0 < n := by
    positivity
  have hsource :
      reciprocalProductThreshold_sourceX j = n * (2 : ℝ) ^ (-52 : ℤ) := by
    simpa [n] using reciprocalProductThreshold_sourceX_eq_scaled j
  have hrecip :
      (1 : ℝ) / reciprocalProductThreshold_sourceX j = (2 : ℝ) ^ (52 : ℕ) / n := by
    rw [hsource]
    field_simp [hnpos.ne']
  have hmidR :
      (((2 ^ 106 : ℕ) : ℝ) <
        (((2 * k + 1) * (2 ^ 52 + j) : ℕ) : ℝ)) := by
    exact_mod_cast hmid
  have hmidR2 :
      (2 : ℝ) ^ (106 : ℕ) < (2 * (k : ℝ) + 1) * n := by
    norm_num [n, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hmidR ⊢
    exact hmidR
  have hx_left_nonneg :
      0 ≤ (1 : ℝ) / reciprocalProductThreshold_sourceX j -
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) :=
    sub_nonneg.mpr (le_of_lt hstrict.1)
  have hx_right_nonpos :
      (1 : ℝ) / reciprocalProductThreshold_sourceX j -
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ 0 :=
    sub_nonpos.mpr (le_of_lt hstrict.2)
  rw [abs_of_nonneg hx_left_nonneg, abs_of_nonpos hx_right_nonpos]
  rw [hrecip]
  have hgoal :
      (2 : ℝ) ^ (52 : ℕ) / n -
          (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) <
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) -
          (2 : ℝ) ^ (52 : ℕ) / n := by
    rw [zpow_neg]
    field_simp [hnpos.ne']
    ring_nf at hmidR2 ⊢
    have hk1 : ((1 + k : ℕ) : ℝ) = 1 + (k : ℝ) := by norm_num
    nlinarith [hmidR2, hk1]
  linarith

set_option maxRecDepth 1200 in
theorem reciprocalProductThreshold_sourceX_reciprocal_right_closer_of_scaled_midpoint
    {j k : ℕ}
    (hstrict :
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) <
          (1 : ℝ) / reciprocalProductThreshold_sourceX j ∧
        (1 : ℝ) / reciprocalProductThreshold_sourceX j <
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hmid : (2 * k + 1) * (2 ^ 52 + j) < (2 ^ 106 : ℕ)) :
    |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)| <
      |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)| := by
  let n : ℝ := ((2 ^ 52 + j : ℕ) : ℝ)
  have hnpos : 0 < n := by
    positivity
  have hsource :
      reciprocalProductThreshold_sourceX j = n * (2 : ℝ) ^ (-52 : ℤ) := by
    simpa [n] using reciprocalProductThreshold_sourceX_eq_scaled j
  have hrecip :
      (1 : ℝ) / reciprocalProductThreshold_sourceX j = (2 : ℝ) ^ (52 : ℕ) / n := by
    rw [hsource]
    field_simp [hnpos.ne']
  have hmidR :
      ((((2 * k + 1) * (2 ^ 52 + j) : ℕ) : ℝ) <
        ((2 ^ 106 : ℕ) : ℝ)) := by
    exact_mod_cast hmid
  have hmidR2 :
      (2 * (k : ℝ) + 1) * n < (2 : ℝ) ^ (106 : ℕ) := by
    norm_num [n, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hmidR ⊢
    exact hmidR
  have hx_left_nonneg :
      0 ≤ (1 : ℝ) / reciprocalProductThreshold_sourceX j -
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) :=
    sub_nonneg.mpr (le_of_lt hstrict.1)
  have hx_right_nonpos :
      (1 : ℝ) / reciprocalProductThreshold_sourceX j -
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) ≤ 0 :=
    sub_nonpos.mpr (le_of_lt hstrict.2)
  rw [abs_of_nonpos hx_right_nonpos, abs_of_nonneg hx_left_nonneg]
  rw [hrecip]
  have hgoal :
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) -
          (2 : ℝ) ^ (52 : ℕ) / n <
        (2 : ℝ) ^ (52 : ℕ) / n -
          (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [zpow_neg]
    field_simp [hnpos.ne']
    ring_nf at hmidR2 ⊢
    have hk1 : ((1 + k : ℕ) : ℝ) = 1 + (k : ℝ) := by norm_num
    nlinarith [hmidR2, hk1]
  linarith

theorem reciprocalProductThreshold_sourceProduct_eq_scaled_of_reciprocal_rounds {j k : ℕ}
    (hround :
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)) :
    reciprocalProductThreshold_sourceProduct j =
      ((2 ^ 52 + j : ℕ) : ℝ) * (k : ℝ) *
        (2 : ℝ) ^ (-105 : ℤ) := by
  rw [reciprocalProductThreshold_sourceProduct, hround]
  unfold reciprocalProductThreshold_sourceX
  norm_num [zpow_neg]
  ring

theorem reciprocalProductThreshold_sourceProduct_lower_midpoint_le_of_scaled_product_ge
    {j k : ℕ}
    (hround :
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤ (2 ^ 52 + j) * k) :
    (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) ≤ reciprocalProductThreshold_sourceProduct j := by
  rw [reciprocalProductThreshold_sourceProduct_eq_scaled_of_reciprocal_rounds hround]
  have hscaled_real :
      (((2 ^ 105 - 2 ^ 51 : ℕ) : ℝ) ≤
        (((2 ^ 52 + j) * k : ℕ) : ℝ)) := by
    exact_mod_cast hscaled
  norm_num [zpow_neg] at hscaled_real ⊢
  nlinarith

theorem reciprocalProductThreshold_sourceProduct_lt_lower_midpoint_of_scaled_product_lt
    {j k : ℕ}
    (hround :
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hscaled :
      (2 ^ 52 + j) * k < (2 ^ 105 - 2 ^ 51 : ℕ)) :
    reciprocalProductThreshold_sourceProduct j < (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) := by
  rw [reciprocalProductThreshold_sourceProduct_eq_scaled_of_reciprocal_rounds hround]
  have hscaled_real :
      ((((2 ^ 52 + j) * k : ℕ) : ℝ) <
        ((2 ^ 105 - 2 ^ 51 : ℕ) : ℝ)) := by
    exact_mod_cast hscaled
  norm_num [zpow_neg] at hscaled_real ⊢
  nlinarith

theorem reciprocalProductThreshold_predecessorX_eq_scaled :
    reciprocalProductThreshold_predecessorX =
      (4503599885106985 : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
  norm_num [reciprocalProductThreshold_predecessorX, reciprocalProductThreshold_predecessorJ, zpow_neg]

theorem reciprocalProductThreshold_predecessorX_finiteSystem :
    ieeeDoubleFormat.finiteSystem reciprocalProductThreshold_predecessorX := by
  refine Or.inr (Or.inl ?_)
  refine ⟨false, 4503599885106985, (1 : ℤ), ?_, ?_, ?_⟩
  · norm_num [ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  · norm_num [ieeeDoubleFormat, exponentInRange]
  · rw [reciprocalProductThreshold_predecessorX_eq_scaled]
    norm_num [ieeeDoubleFormat, normalizedValue, signValue, betaR, zpow_neg]

theorem reciprocalProductThreshold_predecessorX_between_one_two :
    (1 : ℝ) < reciprocalProductThreshold_predecessorX ∧
      reciprocalProductThreshold_predecessorX < (2 : ℝ) := by
  norm_num [reciprocalProductThreshold_predecessorX, reciprocalProductThreshold_predecessorJ, zpow_neg]

/-- The previous source integer gives the immediately adjacent IEEE-double
input gridpoint below the failing candidate. -/
theorem reciprocalProductThreshold_predecessor_candidate_adjacentNormalized :
    ieeeDoubleFormat.realOrderAdjacentNormalized
      reciprocalProductThreshold_predecessorX reciprocalProductThreshold_candidateX := by
  let fmt := ieeeDoubleFormat
  let a : ℝ := fmt.normalizedValue false 4503599885106985 1
  let b : ℝ := fmt.normalizedValue false 4503599885106986 1
  have hm : fmt.normalizedMantissa 4503599885106985 := by
    norm_num [fmt, ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  have hmnext : fmt.normalizedMantissa (4503599885106985 + 1) := by
    norm_num [fmt, ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  have hadj : fmt.realOrderAdjacentNormalized a b :=
    fmt.realOrderAdjacentNormalized_of_sameExponentAdjacentNormalized
      ⟨false, 4503599885106985, (1 : ℤ), hm, hmnext, Or.inl ⟨rfl, rfl⟩⟩
  have ha_value : a = reciprocalProductThreshold_predecessorX := by
    rw [reciprocalProductThreshold_predecessorX_eq_scaled]
    norm_num [a, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hb_value : b = reciprocalProductThreshold_candidateX := by
    rw [reciprocalProductThreshold_candidateX_eq_scaled]
    norm_num [b, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  simpa [ha_value, hb_value] using hadj

theorem reciprocalProductThreshold_predecessorX_lt_candidateX :
    reciprocalProductThreshold_predecessorX < reciprocalProductThreshold_candidateX := by
  norm_num [reciprocalProductThreshold_predecessorX, reciprocalProductThreshold_candidateX,
    reciprocalProductThreshold_predecessorJ, reciprocalProductThreshold_candidateJ, zpow_neg]

theorem reciprocalProductThreshold_candidate_scaled_product_lt_lower_midpoint_threshold :
    (2 ^ 52 + reciprocalProductThreshold_candidateJ) * 9007198739268041 <
      (2 ^ 105 - 2 ^ 51 : ℕ) := by
  norm_num [reciprocalProductThreshold_candidateJ]

theorem reciprocalProductThreshold_predecessor_scaled_product_ge_lower_midpoint_threshold :
    (2 ^ 105 - 2 ^ 51 : ℕ) ≤
      (2 ^ 52 + reciprocalProductThreshold_predecessorJ) * 9007198739268043 := by
  norm_num [reciprocalProductThreshold_predecessorJ]

end FloatingPointFormat
end NumStability

end
