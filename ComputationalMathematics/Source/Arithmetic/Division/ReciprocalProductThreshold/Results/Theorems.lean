-- ComputationalMathematics/Source/Arithmetic/Division/ReciprocalProductThreshold/Results/Theorems.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Whole-owner block relocation.
-- Historical owner: `NumStability.Analysis.`. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import Mathlib.Data.Nat.Factorization.Basic
import ComputationalMathematics.Source.Arithmetic.Division.ReciprocalProduct.Results.Theorems
import ComputationalMathematics.Source.Arithmetic.Division.ReciprocalProductThreshold.Basic

/-!
# Theorems

Relocated from `NumStability.Analysis.` by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


/-!
# Compatibility module

Historical path, retained so existing imports of `NumStability.Analysis.`
keep resolving. Most of its declarations moved unchanged to the
canonical modules imported above.

The declarations still defined below are private declarations and
their users. Lean mangles a private name to
`_private.<module>.<n>.<name>`, so relocating one renames it and
breaks the frozen declaration graph; anything referring to one must
therefore stay with it. This module is a declaration-bearing facade,
not a pure import shim.
-/

noncomputable section

namespace NumStability

namespace FloatingPointFormat

private theorem reciprocalProductThreshold_eq_two_pow_of_dvd_two_pow
    {n k : ℕ} (hn0 : n ≠ 0) (hdvd : n ∣ 2 ^ k) :
    ∃ e, n = 2 ^ e := by
  have hpow0 : (2 ^ k : ℕ) ≠ 0 := by
    exact pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)
  have hle : n.factorization ≤ (2 ^ k : ℕ).factorization :=
    (Nat.factorization_le_iff_dvd hn0 hpow0).2 hdvd
  let e := n.factorization 2
  have hfac : n.factorization = Finsupp.single 2 e := by
    apply Finsupp.ext
    intro p
    by_cases hp2 : p = 2
    · subst p
      simp [e]
    · have hlep : n.factorization p ≤ (2 ^ k : ℕ).factorization p := hle p
      have hpowfac : (2 ^ k : ℕ).factorization p = 0 := by
        simp [Nat.Prime.factorization_pow Nat.prime_two, hp2]
      rw [hpowfac] at hlep
      have hz : n.factorization p = 0 := Nat.eq_zero_of_le_zero hlep
      simpa [Finsupp.single_eq_of_ne hp2] using hz
  exact ⟨e, Nat.eq_pow_of_factorization_eq_single hn0 hfac⟩

private theorem reciprocalProductThreshold_no_two_pow_between_2_52_2_53 {e : ℕ}
    (hlo : 2 ^ 52 < 2 ^ e) (hhi : 2 ^ e < 2 ^ 53) : False := by
  have helo : 52 < e :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).1 hlo
  have hehi : e < 53 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).1 hhi
  omega

theorem reciprocalProductThreshold_reciprocalCellQuotient_remainder_ne_zero_of_pos_lt_candidateJ
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0 := by
  intro hzero
  have hnpos : 0 < 2 ^ 52 + j := by
    positivity
  have hn0 : 2 ^ 52 + j ≠ 0 := Nat.ne_of_gt hnpos
  have hdvd : 2 ^ 52 + j ∣ (2 ^ 105 : ℕ) := Nat.dvd_of_mod_eq_zero hzero
  rcases reciprocalProductThreshold_eq_two_pow_of_dvd_two_pow hn0 hdvd with ⟨e, he⟩
  have hn_gt : 2 ^ 52 < 2 ^ 52 + j := by
    exact Nat.lt_add_of_pos_right hjpos
  have hn_lt : 2 ^ 52 + j < 2 ^ 53 := by
    have hj' : j < 257736490 := by
      simpa [reciprocalProductThreshold_candidateJ] using hj
    norm_num at hj' ⊢
    omega
  rw [he] at hn_gt
  rw [he] at hn_lt
  exact reciprocalProductThreshold_no_two_pow_between_2_52_2_53 hn_gt hn_lt

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_remainder_not_half_of_pos_lt_candidateJ
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) ≠ 2 ^ 52 + j := by
  intro htie
  let n := 2 ^ 52 + j
  let a := (2 ^ 105 : ℕ)
  let q := a / n
  let r := a % n
  have hnpos : 0 < n := by
    positivity
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnpos
  have hdivmod : q * n + r = a := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod a n
  have htie' : 2 * r = n := by
    simpa [n, a, r] using htie
  have hdvd : n ∣ (2 ^ 106 : ℕ) := by
    refine ⟨2 * q + 1, ?_⟩
    have h2a : 2 * a = (2 * q + 1) * n := by
      nlinarith
    have hpow : 2 * a = (2 ^ 106 : ℕ) := by
      norm_num [a]
    rw [← hpow, h2a]
    ring
  rcases reciprocalProductThreshold_eq_two_pow_of_dvd_two_pow hn0 hdvd with ⟨e, he⟩
  have hn_gt : 2 ^ 52 < n := by
    simpa [n] using Nat.lt_add_of_pos_right (n := 2 ^ 52) hjpos
  have hn_lt : n < 2 ^ 53 := by
    have hj' : j < 257736490 := by
      simpa [reciprocalProductThreshold_candidateJ] using hj
    norm_num [n] at hj' ⊢
    omega
  rw [he] at hn_gt
  rw [he] at hn_lt
  exact reciprocalProductThreshold_no_two_pow_between_2_52_2_53 hn_gt hn_lt

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_remainder_half_trichotomy_of_pos_lt_candidateJ
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j ∨
      2 ^ 52 + j < 2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) := by
  exact lt_or_gt_of_ne
    (reciprocalProductThreshold_reciprocalCellQuotient_remainder_not_half_of_pos_lt_candidateJ
      hjpos hj)

private theorem reciprocalProductThreshold_s29_quadratic_remainder_le_threshold_aux
    {j r : ℕ}
    (hj : j < reciprocalProductThreshold_candidateJ)
    (hdiv : 29 * (2 ^ 52 + j) + r = 2 * j * j) :
    r ≤ 2 ^ 51 := by
  by_contra hnot
  have hgt : 2 ^ 51 < r := by
    omega
  have hj' : j < 257736490 := by
    simpa [reciprocalProductThreshold_candidateJ] using hj
  norm_num at hdiv hgt hj' ⊢
  nlinarith

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_remainder_le_threshold_of_quadraticQuotient_eq_29
    {j : ℕ} (hj : j < reciprocalProductThreshold_candidateJ)
    (hs : reciprocalProductThreshold_quadraticRemainderQuotient j = 29) :
    (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≤ 2 ^ 51 := by
  rw [reciprocalProductThreshold_reciprocalCellQuotient_remainder_eq_quadratic_remainder_of_lt_candidateJ
    hj]
  have hdivmod :
      (2 ^ 52 + j) * reciprocalProductThreshold_quadraticRemainderQuotient j +
          (2 * j * j) % (2 ^ 52 + j) = 2 * j * j := by
    simpa [reciprocalProductThreshold_quadraticRemainderQuotient] using!
      Nat.div_add_mod (2 * j * j) (2 ^ 52 + j)
  rw [hs] at hdivmod
  have hdiv29 :
      29 * (2 ^ 52 + j) + (2 * j * j) % (2 ^ 52 + j) = 2 * j * j := by
    simpa [Nat.mul_comm] using hdivmod
  exact reciprocalProductThreshold_s29_quadratic_remainder_le_threshold_aux hj hdiv29

private theorem reciprocalProductThreshold_lower_quadratic_remainder_left_threshold_aux
    {j s r : ℕ} (hs : s ≤ 28)
    (hdiv : s * (2 ^ 52 + j) + r = 2 * j * j)
    (hrem_gt : 2 ^ 51 < r)
    (hrem_left : 2 * r < 2 ^ 52 + j) : False := by
  interval_cases s
  · have hjlo : 33554433 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 33554432 := by omega
      have hjsq : j * j ≤ 33554432 * 33554432 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 58117982 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 58117981 := by omega
      have hjsq : j * j ≤ 58117981 * 58117981 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 75029992 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 75029991 := by omega
      have hjsq : j * j ≤ 75029991 * 75029991 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 88776684 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 88776683 := by omega
      have hjsq : j * j ≤ 88776683 * 88776683 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 100663298 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 100663297 := by omega
      have hjsq : j * j ≤ 100663297 * 100663297 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 111287463 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 111287462 := by omega
      have hjsq : j * j ≤ 111287462 * 111287462 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 120982227 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 120982226 := by omega
      have hjsq : j * j ≤ 120982226 * 120982226 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 129955759 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 129955758 := by omega
      have hjsq : j * j ≤ 129955758 * 129955758 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 138348470 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 138348469 := by omega
      have hjsq : j * j ≤ 138348469 * 138348469 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 146260381 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 146260380 := by omega
      have hjsq : j * j ≤ 146260380 * 146260380 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 153765728 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 153765727 := by omega
      have hjsq : j * j ≤ 153765727 * 153765727 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 160921406 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 160921405 := by omega
      have hjsq : j * j ≤ 160921405 * 160921405 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 167772164 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 167772163 := by omega
      have hjsq : j * j ≤ 167772163 * 167772163 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 174353947 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 174353946 := by omega
      have hjsq : j * j ≤ 174353946 * 174353946 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 180696150 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 180696149 := by omega
      have hjsq : j * j ≤ 180696149 * 180696149 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 186823175 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 186823174 := by omega
      have hjsq : j * j ≤ 186823174 * 186823174 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 192755541 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 192755540 := by omega
      have hjsq : j * j ≤ 192755540 * 192755540 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 198510702 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 198510701 := by omega
      have hjsq : j * j ≤ 198510701 * 198510701 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 204103647 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 204103646 := by omega
      have hjsq : j * j ≤ 204103646 * 204103646 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 209547366 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 209547365 := by omega
      have hjsq : j * j ≤ 209547365 * 209547365 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 214853202 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 214853201 := by omega
      have hjsq : j * j ≤ 214853201 * 214853201 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 220031131 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 220031130 := by omega
      have hjsq : j * j ≤ 220031130 * 220031130 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 225089979 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 225089978 := by omega
      have hjsq : j * j ≤ 225089978 * 225089978 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 230037602 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 230037601 := by omega
      have hjsq : j * j ≤ 230037601 * 230037601 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 234881031 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 234881030 := by omega
      have hjsq : j * j ≤ 234881030 * 234881030 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 239626581 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 239626580 := by omega
      have hjsq : j * j ≤ 239626580 * 239626580 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 244279959 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 244279958 := by omega
      have hjsq : j * j ≤ 244279958 * 244279958 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 248846335 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 248846334 := by omega
      have hjsq : j * j ≤ 248846334 * 248846334 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith
  · have hjlo : 253330414 ≤ j := by
      by_contra hnot
      have hjle : j ≤ 253330413 := by omega
      have hjsq : j * j ≤ 253330413 * 253330413 :=
        Nat.mul_le_mul hjle hjle
      norm_num at hdiv hrem_gt hrem_left hjsq ⊢
      nlinarith
    norm_num at hdiv hrem_gt hrem_left hjlo ⊢
    nlinarith

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_remainder_le_threshold_of_quadraticQuotient_le_28_of_left
    {j : ℕ} (hj : j < reciprocalProductThreshold_candidateJ)
    (hs : reciprocalProductThreshold_quadraticRemainderQuotient j ≤ 28)
    (hrem_left :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j) :
    (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≤ 2 ^ 51 := by
  by_contra hnot
  have hrem_gt_orig : 2 ^ 51 < (2 ^ 105 : ℕ) % (2 ^ 52 + j) := by
    omega
  have hrem_eq :=
    reciprocalProductThreshold_reciprocalCellQuotient_remainder_eq_quadratic_remainder_of_lt_candidateJ
      (j := j) hj
  rw [hrem_eq] at hrem_gt_orig hrem_left
  have hdivmod :
      (2 ^ 52 + j) * reciprocalProductThreshold_quadraticRemainderQuotient j +
          (2 * j * j) % (2 ^ 52 + j) = 2 * j * j := by
    simpa [reciprocalProductThreshold_quadraticRemainderQuotient] using!
      Nat.div_add_mod (2 * j * j) (2 ^ 52 + j)
  have hdiv :
      reciprocalProductThreshold_quadraticRemainderQuotient j * (2 ^ 52 + j) +
          (2 * j * j) % (2 ^ 52 + j) = 2 * j * j := by
    simpa [Nat.mul_comm] using hdivmod
  exact reciprocalProductThreshold_lower_quadratic_remainder_left_threshold_aux hs hdiv
    hrem_gt_orig hrem_left

private theorem reciprocalProductThreshold_ieeeDoubleFormat_minNormalMagnitude_le_half :
    ieeeDoubleFormat.minNormalMagnitude ≤ (1 / 2 : ℝ) := by
  norm_num [ieeeDoubleFormat, minNormalMagnitude, betaR, zpow_neg]
  have hden : (2 : ℝ) ≤ (2 : ℝ) ^ (1022 : ℕ) := by
    exact le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1022 : ℕ) ≠ 0)
  simpa [one_div] using
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden

private theorem reciprocalProductThreshold_four_le_ieeeDoubleFormat_maxFiniteMagnitude :
    (4 : ℝ) ≤ ieeeDoubleFormat.maxFiniteMagnitude := by
  rw [maxFiniteMagnitude, ieeeDoubleFormat, betaR]
  norm_num [zpow_neg]
  change (4 : ℝ) ≤ (2 : ℝ) ^ (1024 : ℕ) *
    (9007199254740991 / 9007199254740992 : ℝ)
  have hfactor :
      (1 / 2 : ℝ) ≤ (9007199254740991 / 9007199254740992 : ℝ) := by
    norm_num
  have hpow_nat : (8 : ℝ) ≤ (2 : ℝ) ^ (1024 : ℕ) := by
    calc
      (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (1024 : ℕ) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have hmul := mul_le_mul hpow_nat hfactor
    (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1024 : ℕ))
  norm_num at hmul
  exact hmul

private theorem reciprocalProductThreshold_midpoint_left_aux {a n q r : ℕ}
    (hdiv : q * n + r = a) (hr : 2 * r < n) :
    2 * a < (2 * q + 1) * n := by
  nlinarith

private theorem reciprocalProductThreshold_midpoint_right_aux {a n q r : ℕ}
    (hdiv : q * n + r = a) (hr : n < 2 * r) :
    (2 * q + 1) * n < 2 * a := by
  nlinarith

private theorem reciprocalProductThreshold_scaled_product_left_aux {a n q r t : ℕ}
    (hdiv : q * n + r = a) (hr : r ≤ t) :
    a - t ≤ n * q := by
  rw [Nat.mul_comm n q]
  omega

private theorem reciprocalProductThreshold_scaled_product_right_aux {a n q r t : ℕ}
    (hdiv : q * n + r = a) (hr : r < n) :
    a - t ≤ n * (q + 1) := by
  have ha_le : a ≤ n * (q + 1) := by
    nlinarith
  exact le_trans (Nat.sub_le a t) ha_le

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_midpoint_left_of_twice_remainder_lt
    {j : ℕ}
    (hrem_lt :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j) :
    (2 ^ 106 : ℕ) <
      (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
        (2 ^ 52 + j) := by
  let n := 2 ^ 52 + j
  let a := (2 ^ 105 : ℕ)
  let q := a / n
  let r := a % n
  have hdivmod : q * n + r = a := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod a n
  have hrem_lt' : 2 * r < n := by
    simpa [n, a, r] using hrem_lt
  have hgoal_aux : 2 * a < (2 * q + 1) * n :=
    reciprocalProductThreshold_midpoint_left_aux hdivmod hrem_lt'
  change 2 * (2 ^ 105 : ℕ) <
    (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) * (2 ^ 52 + j)
  simpa [reciprocalProductThreshold_reciprocalCellQuotient, n, a, q] using hgoal_aux

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_midpoint_right_of_denominator_lt_twice_remainder
    {j : ℕ}
    (hrem_gt :
      2 ^ 52 + j < 2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j))) :
    (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
        (2 ^ 52 + j) <
      (2 ^ 106 : ℕ) := by
  let n := 2 ^ 52 + j
  let a := (2 ^ 105 : ℕ)
  let q := a / n
  let r := a % n
  have hdivmod : q * n + r = a := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod a n
  have hrem_gt' : n < 2 * r := by
    simpa [n, a, r] using hrem_gt
  have hgoal_aux : (2 * q + 1) * n < 2 * a :=
    reciprocalProductThreshold_midpoint_right_aux hdivmod hrem_gt'
  change (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
      (2 ^ 52 + j) <
    2 * (2 ^ 105 : ℕ)
  simpa [reciprocalProductThreshold_reciprocalCellQuotient, n, a, q] using hgoal_aux

theorem
    reciprocalProductThreshold_reciprocalCellQuotient_scaled_product_left_ge_of_remainder_le
    {j : ℕ}
    (hrem_le : ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) ≤ 2 ^ 51) :
    (2 ^ 105 - 2 ^ 51 : ℕ) ≤
      (2 ^ 52 + j) * reciprocalProductThreshold_reciprocalCellQuotient j := by
  let n := 2 ^ 52 + j
  let a := (2 ^ 105 : ℕ)
  let q := a / n
  let r := a % n
  have hdivmod : q * n + r = a := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod a n
  have hrem_le' : r ≤ 2 ^ 51 := by
    simpa [n, a, r] using hrem_le
  have hgoal_aux : a - 2 ^ 51 ≤ n * q :=
    reciprocalProductThreshold_scaled_product_left_aux hdivmod hrem_le'
  change (2 ^ 105 : ℕ) - 2 ^ 51 ≤ n * q
  exact hgoal_aux

theorem reciprocalProductThreshold_reciprocalCellQuotient_scaled_product_right_ge
    {j : ℕ} :
    (2 ^ 105 - 2 ^ 51 : ℕ) ≤
      (2 ^ 52 + j) * (reciprocalProductThreshold_reciprocalCellQuotient j + 1) := by
  let n := 2 ^ 52 + j
  let a := (2 ^ 105 : ℕ)
  let q := a / n
  let r := a % n
  have hnpos : 0 < n := by
    positivity
  have hdivmod : q * n + r = a := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod a n
  have hrem_lt : r < n := by
    simpa [r, n] using Nat.mod_lt a hnpos
  have hgoal_aux : a - 2 ^ 51 ≤ n * (q + 1) :=
    reciprocalProductThreshold_scaled_product_right_aux hdivmod hrem_lt
  change (2 ^ 105 : ℕ) - 2 ^ 51 ≤ n * (q + 1)
  exact hgoal_aux

theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_adjacent_scaled
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hstrict :
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) <
          (1 : ℝ) / reciprocalProductThreshold_sourceX j ∧
        (1 : ℝ) / reciprocalProductThreshold_sourceX j <
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hleftCloser :
      |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
          (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)| <
        |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)|) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  let fmt := ieeeDoubleFormat
  let a : ℝ := fmt.normalizedValue false k 0
  let b : ℝ := fmt.normalizedValue false (k + 1) 0
  let x : ℝ := (1 : ℝ) / reciprocalProductThreshold_sourceX j
  have hadj : fmt.realOrderAdjacentNormalized a b :=
    fmt.realOrderAdjacentNormalized_of_sameExponentAdjacentNormalized
      ⟨false, k, (0 : ℤ), hm, hmnext, Or.inl ⟨rfl, rfl⟩⟩
  have ha_value :
      a = (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [a, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hb_value :
      b = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [b, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hxrange : fmt.finiteNormalRange x := by
    rcases reciprocalProductThreshold_sourceX_between_one_two_of_pos_lt_candidateJ hjpos hj
      with ⟨hxlo, hxhi⟩
    simpa [x, fmt] using
      (reciprocalProduct_ieeeDouble_reciprocal_finiteNormalRange_of_one_lt_x_lt_two
        hxlo hxhi)
  have hstrict' : a < x ∧ x < b := by
    simpa [x, ha_value, hb_value] using hstrict
  have hpolicy :
      fmt.sourceRoundToEvenEvidence x (fmt.finiteRoundToEven x) :=
    fmt.finiteRoundToEven_sourceRoundToEvenEvidence_of_finiteNormalRange
      hxrange
  have hleftCloser' : |x - a| < |x - b| := by
    simpa [x, ha_value, hb_value] using hleftCloser
  have hround : fmt.finiteRoundToEven x = a :=
    fmt.sourceRoundToEvenEvidence_eq_left_of_realOrderAdjacent_strict_between_left_closer
      hpolicy hadj hstrict' hleftCloser'
  change fmt.finiteRoundToEven ((1 : ℝ) / reciprocalProductThreshold_sourceX j) =
    (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
  simpa [x, fmt, ha_value] using hround

theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_adjacent_scaled
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hstrict :
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) <
          (1 : ℝ) / reciprocalProductThreshold_sourceX j ∧
        (1 : ℝ) / reciprocalProductThreshold_sourceX j <
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hrightCloser :
      |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)| <
        |(1 : ℝ) / reciprocalProductThreshold_sourceX j -
          (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)|) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  let fmt := ieeeDoubleFormat
  let a : ℝ := fmt.normalizedValue false k 0
  let b : ℝ := fmt.normalizedValue false (k + 1) 0
  let x : ℝ := (1 : ℝ) / reciprocalProductThreshold_sourceX j
  have hadj : fmt.realOrderAdjacentNormalized a b :=
    fmt.realOrderAdjacentNormalized_of_sameExponentAdjacentNormalized
      ⟨false, k, (0 : ℤ), hm, hmnext, Or.inl ⟨rfl, rfl⟩⟩
  have ha_value :
      a = (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [a, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hb_value :
      b = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [b, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hxrange : fmt.finiteNormalRange x := by
    rcases reciprocalProductThreshold_sourceX_between_one_two_of_pos_lt_candidateJ hjpos hj
      with ⟨hxlo, hxhi⟩
    simpa [x, fmt] using
      (reciprocalProduct_ieeeDouble_reciprocal_finiteNormalRange_of_one_lt_x_lt_two
        hxlo hxhi)
  have hstrict' : a < x ∧ x < b := by
    simpa [x, ha_value, hb_value] using hstrict
  have hpolicy :
      fmt.sourceRoundToEvenEvidence x (fmt.finiteRoundToEven x) :=
    fmt.finiteRoundToEven_sourceRoundToEvenEvidence_of_finiteNormalRange
      hxrange
  have hrightCloser' : |x - b| < |x - a| := by
    simpa [x, ha_value, hb_value] using hrightCloser
  have hround : fmt.finiteRoundToEven x = b :=
    fmt.sourceRoundToEvenEvidence_eq_right_of_realOrderAdjacent_strict_between_right_closer
      hpolicy hadj hstrict' hrightCloser'
  change fmt.finiteRoundToEven ((1 : ℝ) / reciprocalProductThreshold_sourceX j) =
    ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
  simpa [x, fmt, hb_value] using hround

set_option maxRecDepth 10000 in
theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_scaled_interval_midpoint
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo :
      (k : ℝ) * ((2 ^ 52 + j : ℕ) : ℝ) < (2 : ℝ) ^ (105 : ℕ))
    (hhi :
      (2 : ℝ) ^ (105 : ℕ) <
        ((k + 1 : ℕ) : ℝ) * ((2 ^ 52 + j : ℕ) : ℝ))
    (hmid : (2 ^ 106 : ℕ) < (2 * k + 1) * (2 ^ 52 + j)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  have hstrict :=
    reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_scaled_interval
      (j := j) (k := k) hlo hhi
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_adjacent_scaled
      hjpos hj hm hmnext hstrict
      (reciprocalProductThreshold_sourceX_reciprocal_left_closer_of_scaled_midpoint
        hstrict hmid)

set_option maxRecDepth 10000 in
theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_scaled_interval_midpoint
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo :
      (k : ℝ) * ((2 ^ 52 + j : ℕ) : ℝ) < (2 : ℝ) ^ (105 : ℕ))
    (hhi :
      (2 : ℝ) ^ (105 : ℕ) <
        ((k + 1 : ℕ) : ℝ) * ((2 ^ 52 + j : ℕ) : ℝ))
    (hmid : (2 * k + 1) * (2 ^ 52 + j) < (2 ^ 106 : ℕ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  have hstrict :=
    reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_scaled_interval
      (j := j) (k := k) hlo hhi
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_adjacent_scaled
      hjpos hj hm hmnext hstrict
      (reciprocalProductThreshold_sourceX_reciprocal_right_closer_of_scaled_midpoint
        hstrict hmid)

theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_nat_interval_midpoint
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo : k * (2 ^ 52 + j) < (2 ^ 105 : ℕ))
    (hhi : (2 ^ 105 : ℕ) < (k + 1) * (2 ^ 52 + j))
    (hmid : (2 ^ 106 : ℕ) < (2 * k + 1) * (2 ^ 52 + j)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  have hstrict :=
    reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_nat_scaled_interval
      (j := j) (k := k) hlo hhi
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_adjacent_scaled
      hjpos hj hm hmnext hstrict
      (reciprocalProductThreshold_sourceX_reciprocal_left_closer_of_scaled_midpoint
        hstrict hmid)

theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_nat_interval_midpoint
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo : k * (2 ^ 52 + j) < (2 ^ 105 : ℕ))
    (hhi : (2 ^ 105 : ℕ) < (k + 1) * (2 ^ 52 + j))
    (hmid : (2 * k + 1) * (2 ^ 52 + j) < (2 ^ 106 : ℕ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  have hstrict :=
    reciprocalProductThreshold_sourceX_reciprocal_strict_between_of_nat_scaled_interval
      (j := j) (k := k) hlo hhi
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_adjacent_scaled
      hjpos hj hm hmnext hstrict
      (reciprocalProductThreshold_sourceX_reciprocal_right_closer_of_scaled_midpoint
        hstrict hmid)

theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_quotient_midpoint
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hm :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j))
    (hmnext :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j + 1))
    (hmid :
      (2 ^ 106 : ℕ) <
        (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      (reciprocalProductThreshold_reciprocalCellQuotient j : ℝ) *
        (2 : ℝ) ^ (-53 : ℤ) := by
  rcases reciprocalProductThreshold_reciprocalCellQuotient_nat_scaled_interval
      (j := j) hrem with ⟨hlo, hhi⟩
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_nat_interval_midpoint
      hjpos hj hm hmnext hlo hhi hmid

theorem reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_quotient_midpoint
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hm :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j))
    (hmnext :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j + 1))
    (hmid :
      (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j) <
        (2 ^ 106 : ℕ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      ((reciprocalProductThreshold_reciprocalCellQuotient j + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-53 : ℤ) := by
  rcases reciprocalProductThreshold_reciprocalCellQuotient_nat_scaled_interval
      (j := j) hrem with ⟨hlo, hhi⟩
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_nat_interval_midpoint
      hjpos hj hm hmnext hlo hhi hmid

theorem
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_quotient_midpoint_of_pos_lt_candidateJ
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hmid :
      (2 ^ 106 : ℕ) <
        (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      (reciprocalProductThreshold_reciprocalCellQuotient j : ℝ) *
        (2 : ℝ) ^ (-53 : ℤ) := by
  rcases
      reciprocalProductThreshold_reciprocalCellQuotient_normalizedMantissas_of_pos_lt_candidateJ
        hjpos hj with ⟨hm, hmnext⟩
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_quotient_midpoint
      hjpos hj hrem hm hmnext hmid

theorem
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_quotient_midpoint_of_pos_lt_candidateJ
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hmid :
      (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j) <
        (2 ^ 106 : ℕ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      ((reciprocalProductThreshold_reciprocalCellQuotient j + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-53 : ℤ) := by
  rcases
      reciprocalProductThreshold_reciprocalCellQuotient_normalizedMantissas_of_pos_lt_candidateJ
        hjpos hj with ⟨hm, hmnext⟩
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_quotient_midpoint
      hjpos hj hrem hm hmnext hmid

theorem
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_quotient_remainder_lt_half
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hrem_lt :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      (reciprocalProductThreshold_reciprocalCellQuotient j : ℝ) *
        (2 : ℝ) ^ (-53 : ℤ) := by
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_quotient_midpoint_of_pos_lt_candidateJ
      hjpos hj hrem
      (reciprocalProductThreshold_reciprocalCellQuotient_midpoint_left_of_twice_remainder_lt
        hrem_lt)

theorem
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_quotient_remainder_gt_half
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hrem_gt :
      2 ^ 52 + j < 2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j))) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
      ((reciprocalProductThreshold_reciprocalCellQuotient j + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-53 : ℤ) := by
  exact
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_quotient_midpoint_of_pos_lt_candidateJ
      hjpos hj hrem
      (reciprocalProductThreshold_reciprocalCellQuotient_midpoint_right_of_denominator_lt_twice_remainder
        hrem_gt)

theorem reciprocalProductThreshold_sourceX_rounding_options_of_pos_lt_candidateJ {j : ℕ}
    (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
          (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) ∨
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
          (1 : ℝ) := by
  rcases reciprocalProductThreshold_sourceX_between_one_two_of_pos_lt_candidateJ hjpos hj
    with ⟨hxlo, hxhi⟩
  exact reciprocalProduct_ieeeDouble_reciprocal_product_rounding_options hxlo hxhi

theorem reciprocalProductThreshold_sourceProduct_mem_window_of_pos_lt_candidateJ {j : ℕ}
    (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    ieeeDoubleFormat.finiteNormalRange (reciprocalProductThreshold_sourceProduct j) ∧
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) ≤ reciprocalProductThreshold_sourceProduct j ∧
      reciprocalProductThreshold_sourceProduct j ≤ (1 : ℝ) + (2 : ℝ) ^ (-53 : ℤ) := by
  rcases reciprocalProductThreshold_sourceX_between_one_two_of_pos_lt_candidateJ hjpos hj
    with ⟨hxlo, hxhi⟩
  simpa [reciprocalProductThreshold_sourceProduct] using
    reciprocalProduct_ieeeDouble_reciprocal_product_mem_window_of_one_lt_x_lt_two
      hxlo hxhi

theorem reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_sourceProduct_lt_lower_midpoint
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hlt : reciprocalProductThreshold_sourceProduct j <
      (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) := by
  rcases reciprocalProductThreshold_sourceProduct_mem_window_of_pos_lt_candidateJ hjpos hj
    with ⟨hzrange, hzlo, _hzhi⟩
  have hround :
      ieeeDoubleFormat.finiteRoundToEven (reciprocalProductThreshold_sourceProduct j) =
        (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) :=
    reciprocalProduct_ieeeDouble_rounds_to_predecessor_of_mem_lower_half_cell
      hzrange hzlo hlt
  simpa [reciprocalProductThreshold_sourceProduct, finiteRoundToEvenOp] using! hround

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_lower_midpoint_le {j : ℕ}
    (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hmid :
      (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) ≤ reciprocalProductThreshold_sourceProduct j) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  rcases reciprocalProductThreshold_sourceProduct_mem_window_of_pos_lt_candidateJ hjpos hj
    with ⟨hzrange, _hzlo, hzhi⟩
  have hround :
      ieeeDoubleFormat.finiteRoundToEven (reciprocalProductThreshold_sourceProduct j) =
        (1 : ℝ) := by
    by_cases hle_one : reciprocalProductThreshold_sourceProduct j ≤ (1 : ℝ)
    · exact reciprocalProduct_ieeeDouble_rounds_to_one_of_mem_lower_middle_half_cell
        hzrange hmid hle_one
    · have hone_le : (1 : ℝ) ≤ reciprocalProductThreshold_sourceProduct j :=
        le_of_lt (lt_of_not_ge hle_one)
      exact reciprocalProduct_ieeeDouble_rounds_to_one_of_mem_upper_half_cell
        hzrange hone_le hzhi
  simpa [reciprocalProductThreshold_sourceProduct, finiteRoundToEvenOp] using! hround

theorem reciprocalProductThreshold_sourceX_rounds_to_one_iff_lower_midpoint_le {j : ℕ}
    (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
        (1 : ℝ) ↔
      (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) ≤ reciprocalProductThreshold_sourceProduct j := by
  constructor
  · intro hround
    by_contra hnot
    have hlt :
        reciprocalProductThreshold_sourceProduct j <
          (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) := lt_of_not_ge hnot
    have hpred :=
      reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_sourceProduct_lt_lower_midpoint
        hjpos hj hlt
    have hpred_ne_one :
        (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) ≠ (1 : ℝ) := by
      norm_num [zpow_neg]
    have hpred_eq_one :
        (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) = (1 : ℝ) := by
      rw [← hpred, hround]
    exact hpred_ne_one hpred_eq_one
  · exact reciprocalProductThreshold_sourceX_rounds_to_one_of_lower_midpoint_le hjpos hj

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_reciprocal_scaled_product_ge
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hround :
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤ (2 ^ 52 + j) * k) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) :=
  reciprocalProductThreshold_sourceX_rounds_to_one_of_lower_midpoint_le hjpos hj
    (reciprocalProductThreshold_sourceProduct_lower_midpoint_le_of_scaled_product_ge
      hround hscaled)

theorem reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_reciprocal_scaled_product_lt
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hround :
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ))
    (hscaled :
      (2 ^ 52 + j) * k < (2 ^ 105 - 2 ^ 51 : ℕ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) :=
  reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_sourceProduct_lt_lower_midpoint
    hjpos hj
    (reciprocalProductThreshold_sourceProduct_lt_lower_midpoint_of_scaled_product_lt
      hround hscaled)

theorem reciprocalProductThreshold_sourceX_rounds_to_one_iff_reciprocal_scaled_product_ge
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hround :
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j) =
        (k : ℝ) * (2 : ℝ) ^ (-53 : ℤ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
        (1 : ℝ) ↔
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤ (2 ^ 52 + j) * k := by
  constructor
  · intro hone
    by_contra hnot
    have hlt : (2 ^ 52 + j) * k < (2 ^ 105 - 2 ^ 51 : ℕ) :=
      Nat.lt_of_not_ge hnot
    have hpred :=
      reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_reciprocal_scaled_product_lt
        hjpos hj hround hlt
    have hpred_ne_one :
        (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) ≠ (1 : ℝ) := by
      norm_num [zpow_neg]
    have hpred_eq_one :
        (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) = (1 : ℝ) := by
      rw [← hpred, hone]
    exact hpred_ne_one hpred_eq_one
  · exact
      reciprocalProductThreshold_sourceX_rounds_to_one_of_reciprocal_scaled_product_ge
        hjpos hj hround

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_nat_certificate
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo : k * (2 ^ 52 + j) < (2 ^ 105 : ℕ))
    (hhi : (2 ^ 105 : ℕ) < (k + 1) * (2 ^ 52 + j))
    (hmid : (2 ^ 106 : ℕ) < (2 * k + 1) * (2 ^ 52 + j))
    (hscaled : (2 ^ 105 - 2 ^ 51 : ℕ) ≤ (2 ^ 52 + j) * k) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  have hround :=
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_nat_interval_midpoint
      hjpos hj hm hmnext hlo hhi hmid
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_reciprocal_scaled_product_ge
      hjpos hj hround hscaled

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_nat_certificate
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo : k * (2 ^ 52 + j) < (2 ^ 105 : ℕ))
    (hhi : (2 ^ 105 : ℕ) < (k + 1) * (2 ^ 52 + j))
    (hmid : (2 * k + 1) * (2 ^ 52 + j) < (2 ^ 106 : ℕ))
    (hscaled : (2 ^ 105 - 2 ^ 51 : ℕ) ≤ (2 ^ 52 + j) * (k + 1)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  have hround :=
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_nat_interval_midpoint
      hjpos hj hm hmnext hlo hhi hmid
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_reciprocal_scaled_product_ge
      (j := j) (k := k + 1) hjpos hj hround hscaled

theorem reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_left_reciprocal_nat_certificate
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo : k * (2 ^ 52 + j) < (2 ^ 105 : ℕ))
    (hhi : (2 ^ 105 : ℕ) < (k + 1) * (2 ^ 52 + j))
    (hmid : (2 ^ 106 : ℕ) < (2 * k + 1) * (2 ^ 52 + j))
    (hscaled : (2 ^ 52 + j) * k < (2 ^ 105 - 2 ^ 51 : ℕ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) := by
  have hround :=
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_nat_interval_midpoint
      hjpos hj hm hmnext hlo hhi hmid
  exact
    reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_reciprocal_scaled_product_lt
      hjpos hj hround hscaled

theorem reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_right_reciprocal_nat_certificate
    {j k : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hm : ieeeDoubleFormat.normalizedMantissa k)
    (hmnext : ieeeDoubleFormat.normalizedMantissa (k + 1))
    (hlo : k * (2 ^ 52 + j) < (2 ^ 105 : ℕ))
    (hhi : (2 ^ 105 : ℕ) < (k + 1) * (2 ^ 52 + j))
    (hmid : (2 * k + 1) * (2 ^ 52 + j) < (2 ^ 106 : ℕ))
    (hscaled : (2 ^ 52 + j) * (k + 1) < (2 ^ 105 - 2 ^ 51 : ℕ)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) := by
  have hround :=
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_nat_interval_midpoint
      hjpos hj hm hmnext hlo hhi hmid
  exact
    reciprocalProductThreshold_sourceX_rounds_to_predecessor_of_reciprocal_scaled_product_lt
      (j := j) (k := k + 1) hjpos hj hround hscaled

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_certificate
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hm :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j))
    (hmnext :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j + 1))
    (hmid :
      (2 ^ 106 : ℕ) <
        (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j))
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤
        (2 ^ 52 + j) * reciprocalProductThreshold_reciprocalCellQuotient j) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  have hround :=
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_left_of_quotient_midpoint
      hjpos hj hrem hm hmnext hmid
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_reciprocal_scaled_product_ge
      hjpos hj hround hscaled

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_certificate
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hm :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j))
    (hmnext :
      ieeeDoubleFormat.normalizedMantissa
        (reciprocalProductThreshold_reciprocalCellQuotient j + 1))
    (hmid :
      (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j) <
        (2 ^ 106 : ℕ))
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤
        (2 ^ 52 + j) * (reciprocalProductThreshold_reciprocalCellQuotient j + 1)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  have hround :=
    reciprocalProductThreshold_sourceX_reciprocal_rounds_to_right_of_quotient_midpoint
      hjpos hj hrem hm hmnext hmid
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_reciprocal_scaled_product_ge
      (j := j) (k := reciprocalProductThreshold_reciprocalCellQuotient j + 1)
      hjpos hj hround hscaled

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_integer_certificate
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hmid :
      (2 ^ 106 : ℕ) <
        (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j))
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤
        (2 ^ 52 + j) * reciprocalProductThreshold_reciprocalCellQuotient j) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  rcases
      reciprocalProductThreshold_reciprocalCellQuotient_normalizedMantissas_of_pos_lt_candidateJ
        hjpos hj with ⟨hm, hmnext⟩
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_certificate
      hjpos hj hrem hm hmnext hmid hscaled

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_integer_certificate
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hmid :
      (2 * reciprocalProductThreshold_reciprocalCellQuotient j + 1) *
          (2 ^ 52 + j) <
        (2 ^ 106 : ℕ))
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤
        (2 ^ 52 + j) * (reciprocalProductThreshold_reciprocalCellQuotient j + 1)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  rcases
      reciprocalProductThreshold_reciprocalCellQuotient_normalizedMantissas_of_pos_lt_candidateJ
        hjpos hj with ⟨hm, hmnext⟩
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_certificate
      hjpos hj hrem hm hmnext hmid hscaled

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_remainder_certificate
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hrem_lt :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j)
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤
        (2 ^ 52 + j) * reciprocalProductThreshold_reciprocalCellQuotient j) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_integer_certificate
      hjpos hj hrem
      (reciprocalProductThreshold_reciprocalCellQuotient_midpoint_left_of_twice_remainder_lt
        hrem_lt)
      hscaled

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_remainder_certificate
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hrem_gt :
      2 ^ 52 + j < 2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)))
    (hscaled :
      (2 ^ 105 - 2 ^ 51 : ℕ) ≤
        (2 ^ 52 + j) * (reciprocalProductThreshold_reciprocalCellQuotient j + 1)) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_integer_certificate
      hjpos hj hrem
      (reciprocalProductThreshold_reciprocalCellQuotient_midpoint_right_of_denominator_lt_twice_remainder
        hrem_gt)
      hscaled

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_remainder_le_threshold
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0)
    (hrem_lt :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j)
    (hrem_le : ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) ≤ 2 ^ 51) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_remainder_certificate
      hjpos hj hrem hrem_lt
      (reciprocalProductThreshold_reciprocalCellQuotient_scaled_product_left_ge_of_remainder_le
        hrem_le)

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_remainder_lt_half_le_threshold
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem_lt :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j)
    (hrem_le : ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) ≤ 2 ^ 51) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_remainder_le_threshold
      hjpos hj
      (reciprocalProductThreshold_reciprocalCellQuotient_remainder_ne_zero_of_pos_lt_candidateJ
        hjpos hj)
      hrem_lt hrem_le

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quadraticQuotient_eq_29
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem_lt :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j)
    (hs : reciprocalProductThreshold_quadraticRemainderQuotient j = 29) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_remainder_lt_half_le_threshold
      hjpos hj hrem_lt
      (reciprocalProductThreshold_reciprocalCellQuotient_remainder_le_threshold_of_quadraticQuotient_eq_29
        hj hs)

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quadraticQuotient_le_28
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem_lt :
      2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j)) < 2 ^ 52 + j)
    (hs : reciprocalProductThreshold_quadraticRemainderQuotient j ≤ 28) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quotient_remainder_lt_half_le_threshold
      hjpos hj hrem_lt
      (reciprocalProductThreshold_reciprocalCellQuotient_remainder_le_threshold_of_quadraticQuotient_le_28_of_left
        hj hs hrem_lt)

theorem
    reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_remainder_gt_half
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hrem_gt :
      2 ^ 52 + j < 2 * ((2 ^ 105 : ℕ) % (2 ^ 52 + j))) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  have hrem : (2 ^ 105 : ℕ) % (2 ^ 52 + j) ≠ 0 := by
    intro hzero
    omega
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_remainder_certificate
      hjpos hj hrem hrem_gt
      reciprocalProductThreshold_reciprocalCellQuotient_scaled_product_right_ge

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_quadraticQuotient_le_28
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hs : reciprocalProductThreshold_quadraticRemainderQuotient j ≤ 28) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  rcases
      reciprocalProductThreshold_reciprocalCellQuotient_remainder_half_trichotomy_of_pos_lt_candidateJ
        hjpos hj with hrem_lt | hrem_gt
  · exact
      reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quadraticQuotient_le_28
        hjpos hj hrem_lt hs
  · exact
      reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_remainder_gt_half
        hjpos hj hrem_gt

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_quadraticQuotient_eq_29
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ)
    (hs : reciprocalProductThreshold_quadraticRemainderQuotient j = 29) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  rcases
      reciprocalProductThreshold_reciprocalCellQuotient_remainder_half_trichotomy_of_pos_lt_candidateJ
        hjpos hj with hrem_lt | hrem_gt
  · exact
      reciprocalProductThreshold_sourceX_rounds_to_one_of_left_reciprocal_quadraticQuotient_eq_29
        hjpos hj hrem_lt hs
  · exact
      reciprocalProductThreshold_sourceX_rounds_to_one_of_right_reciprocal_quotient_remainder_gt_half
        hjpos hj hrem_gt

theorem reciprocalProductThreshold_sourceX_rounds_to_one_of_pos_lt_candidateJ
    {j : ℕ} (hjpos : 0 < j) (hj : j < reciprocalProductThreshold_candidateJ) :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul (reciprocalProductThreshold_sourceX j)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX j)) =
      (1 : ℝ) := by
  have hsle29 :=
    reciprocalProductThreshold_quadraticRemainderQuotient_le_29_of_lt_candidateJ
      (j := j) hj
  by_cases hsle28 : reciprocalProductThreshold_quadraticRemainderQuotient j ≤ 28
  · exact reciprocalProductThreshold_sourceX_rounds_to_one_of_quadraticQuotient_le_28
      hjpos hj hsle28
  · have hs29 : reciprocalProductThreshold_quadraticRemainderQuotient j = 29 := by
      omega
    exact reciprocalProductThreshold_sourceX_rounds_to_one_of_quadraticQuotient_eq_29
      hjpos hj hs29

/-- For the candidate, the rounded reciprocal is the lower
IEEE-double endpoint with mantissa `9007198739268041`. -/
theorem reciprocalProductThreshold_candidate_reciprocal_rounds_to_lower :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) reciprocalProductThreshold_candidateX =
      (9007198739268041 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  let fmt := ieeeDoubleFormat
  let a : ℝ := fmt.normalizedValue false 9007198739268041 0
  let b : ℝ := fmt.normalizedValue false 9007198739268042 0
  let x : ℝ := (1 : ℝ) / reciprocalProductThreshold_candidateX
  have hmx : fmt.normalizedMantissa 9007198739268041 := by
    norm_num [fmt, ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  have hmnext : fmt.normalizedMantissa (9007198739268041 + 1) := by
    norm_num [fmt, ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  have hadj : fmt.realOrderAdjacentNormalized a b :=
    fmt.realOrderAdjacentNormalized_of_sameExponentAdjacentNormalized
      ⟨false, 9007198739268041, (0 : ℤ), hmx, hmnext,
        Or.inl ⟨rfl, rfl⟩⟩
  have ha_value :
      a = (9007198739268041 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [a, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hb_value :
      b = (9007198739268042 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [b, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hxrange : fmt.finiteNormalRange x := by
    rcases reciprocalProductThreshold_candidateX_between_one_two with ⟨hxlo, hxhi⟩
    simpa [x, fmt] using
      (reciprocalProduct_ieeeDouble_reciprocal_finiteNormalRange_of_one_lt_x_lt_two
        hxlo hxhi)
  have hstrict : a < x ∧ x < b := by
    rw [ha_value, hb_value]
    norm_num [x, reciprocalProductThreshold_candidateX, reciprocalProductThreshold_candidateJ, zpow_neg]
  have hpolicy :
      fmt.sourceRoundToEvenEvidence x (fmt.finiteRoundToEven x) :=
    fmt.finiteRoundToEven_sourceRoundToEvenEvidence_of_finiteNormalRange
      hxrange
  have hleftCloser : |x - a| < |x - b| := by
    rw [ha_value, hb_value]
    norm_num [x, reciprocalProductThreshold_candidateX, reciprocalProductThreshold_candidateJ, zpow_neg]
  have hround : fmt.finiteRoundToEven x = a :=
    fmt.sourceRoundToEvenEvidence_eq_left_of_realOrderAdjacent_strict_between_left_closer
      hpolicy hadj hstrict hleftCloser
  change fmt.finiteRoundToEven ((1 : ℝ) / reciprocalProductThreshold_candidateX) =
    (9007198739268041 : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
  simpa [x, fmt, ha_value] using hround

theorem reciprocalProductThreshold_candidate_reciprocal_product_eq :
    reciprocalProductThreshold_candidateX *
        ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) reciprocalProductThreshold_candidateX =
      (1 : ℝ) - (2251799886937606 : ℝ) * (2 : ℝ) ^ (-105 : ℤ) := by
  rw [reciprocalProductThreshold_candidate_reciprocal_rounds_to_lower]
  norm_num [reciprocalProductThreshold_candidateX, reciprocalProductThreshold_candidateJ, zpow_neg]

theorem reciprocalProductThreshold_sourceProduct_candidateJ :
    reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_candidateJ =
      (1 : ℝ) - (2251799886937606 : ℝ) * (2 : ℝ) ^ (-105 : ℤ) := by
  simpa [reciprocalProductThreshold_sourceProduct, reciprocalProductThreshold_sourceX_candidateJ] using
    reciprocalProductThreshold_candidate_reciprocal_product_eq

theorem reciprocalProductThreshold_sourceProduct_candidateJ_mem_window :
    ieeeDoubleFormat.finiteNormalRange (reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_candidateJ) ∧
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) ≤
        reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_candidateJ ∧
      reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_candidateJ ≤
        (1 : ℝ) + (2 : ℝ) ^ (-53 : ℤ) := by
  rcases reciprocalProductThreshold_candidateX_between_one_two with ⟨hxlo, hxhi⟩
  simpa [reciprocalProductThreshold_sourceProduct, reciprocalProductThreshold_sourceX_candidateJ] using
    reciprocalProduct_ieeeDouble_reciprocal_product_mem_window_of_one_lt_x_lt_two
      hxlo hxhi

theorem reciprocalProductThreshold_candidate_sourceProduct_lt_lower_midpoint :
    reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_candidateJ <
      (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) := by
  rw [reciprocalProductThreshold_sourceProduct_candidateJ]
  norm_num [zpow_neg]

theorem reciprocalProductThreshold_candidate_rounds_to_predecessor_of_sourceProduct_lower_midpoint :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul
        (reciprocalProductThreshold_sourceX reciprocalProductThreshold_candidateJ)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX reciprocalProductThreshold_candidateJ)) =
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) := by
  rcases reciprocalProductThreshold_sourceProduct_candidateJ_mem_window with
    ⟨hzrange, hzlo, _hzhi⟩
  have hround :
      ieeeDoubleFormat.finiteRoundToEven
          (reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_candidateJ) =
        (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) :=
    reciprocalProduct_ieeeDouble_rounds_to_predecessor_of_mem_lower_half_cell
      hzrange hzlo reciprocalProductThreshold_candidate_sourceProduct_lt_lower_midpoint
  simpa [reciprocalProductThreshold_sourceProduct, finiteRoundToEvenOp] using! hround

/-- The immediately preceding `j` still rounds its reciprocal downward, but
not far enough to make the final product leave `1`'s round-to-even cell. -/
theorem reciprocalProductThreshold_predecessor_reciprocal_rounds_to_lower :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) reciprocalProductThreshold_predecessorX =
      (9007198739268043 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  let fmt := ieeeDoubleFormat
  let a : ℝ := fmt.normalizedValue false 9007198739268043 0
  let b : ℝ := fmt.normalizedValue false 9007198739268044 0
  let x : ℝ := (1 : ℝ) / reciprocalProductThreshold_predecessorX
  have hmx : fmt.normalizedMantissa 9007198739268043 := by
    norm_num [fmt, ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  have hmnext : fmt.normalizedMantissa (9007198739268043 + 1) := by
    norm_num [fmt, ieeeDoubleFormat, normalizedMantissa, mantissaInRange,
      minNormalMantissa]
  have hadj : fmt.realOrderAdjacentNormalized a b :=
    fmt.realOrderAdjacentNormalized_of_sameExponentAdjacentNormalized
      ⟨false, 9007198739268043, (0 : ℤ), hmx, hmnext,
        Or.inl ⟨rfl, rfl⟩⟩
  have ha_value :
      a = (9007198739268043 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [a, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hb_value :
      b = (9007198739268044 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    norm_num [b, fmt, ieeeDoubleFormat, normalizedValue, signValue, betaR,
      zpow_neg]
  have hxrange : fmt.finiteNormalRange x := by
    rcases reciprocalProductThreshold_predecessorX_between_one_two with ⟨hxlo, hxhi⟩
    simpa [x, fmt] using
      (reciprocalProduct_ieeeDouble_reciprocal_finiteNormalRange_of_one_lt_x_lt_two
        hxlo hxhi)
  have hstrict : a < x ∧ x < b := by
    rw [ha_value, hb_value]
    norm_num [x, reciprocalProductThreshold_predecessorX, reciprocalProductThreshold_predecessorJ, zpow_neg]
  have hpolicy :
      fmt.sourceRoundToEvenEvidence x (fmt.finiteRoundToEven x) :=
    fmt.finiteRoundToEven_sourceRoundToEvenEvidence_of_finiteNormalRange
      hxrange
  have hleftCloser : |x - a| < |x - b| := by
    rw [ha_value, hb_value]
    norm_num [x, reciprocalProductThreshold_predecessorX, reciprocalProductThreshold_predecessorJ, zpow_neg]
  have hround : fmt.finiteRoundToEven x = a :=
    fmt.sourceRoundToEvenEvidence_eq_left_of_realOrderAdjacent_strict_between_left_closer
      hpolicy hadj hstrict hleftCloser
  change fmt.finiteRoundToEven ((1 : ℝ) / reciprocalProductThreshold_predecessorX) =
    (9007198739268043 : ℝ) * (2 : ℝ) ^ (-53 : ℤ)
  simpa [x, fmt, ha_value] using hround

theorem reciprocalProductThreshold_predecessor_reciprocal_product_eq :
    reciprocalProductThreshold_predecessorX *
        ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) reciprocalProductThreshold_predecessorX =
      (1 : ℝ) - (2251798855991677 : ℝ) * (2 : ℝ) ^ (-105 : ℤ) := by
  rw [reciprocalProductThreshold_predecessor_reciprocal_rounds_to_lower]
  norm_num [reciprocalProductThreshold_predecessorX, reciprocalProductThreshold_predecessorJ, zpow_neg]

theorem reciprocalProductThreshold_sourceProduct_predecessorJ :
    reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_predecessorJ =
      (1 : ℝ) - (2251798855991677 : ℝ) * (2 : ℝ) ^ (-105 : ℤ) := by
  simpa [reciprocalProductThreshold_sourceProduct, reciprocalProductThreshold_sourceX_predecessorJ] using
    reciprocalProductThreshold_predecessor_reciprocal_product_eq

theorem reciprocalProductThreshold_predecessor_sourceProduct_lower_midpoint_le :
    (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) ≤
      reciprocalProductThreshold_sourceProduct reciprocalProductThreshold_predecessorJ := by
  rw [reciprocalProductThreshold_sourceProduct_predecessorJ]
  norm_num [zpow_neg]

theorem reciprocalProductThreshold_predecessor_rounds_to_one_of_sourceProduct_lower_midpoint :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul
        (reciprocalProductThreshold_sourceX reciprocalProductThreshold_predecessorJ)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX reciprocalProductThreshold_predecessorJ)) =
      (1 : ℝ) :=
  reciprocalProductThreshold_sourceX_rounds_to_one_of_lower_midpoint_le
    (by norm_num [reciprocalProductThreshold_predecessorJ])
    (by norm_num [reciprocalProductThreshold_predecessorJ, reciprocalProductThreshold_candidateJ])
    reciprocalProductThreshold_predecessor_sourceProduct_lower_midpoint_le

theorem reciprocalProductThreshold_predecessor_rounds_to_one_of_scaled_product_certificate :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul
        (reciprocalProductThreshold_sourceX reciprocalProductThreshold_predecessorJ)
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX reciprocalProductThreshold_predecessorJ)) =
      (1 : ℝ) := by
  have hround :
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) (reciprocalProductThreshold_sourceX reciprocalProductThreshold_predecessorJ) =
        (9007198739268043 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    simpa [reciprocalProductThreshold_sourceX_predecessorJ] using
      reciprocalProductThreshold_predecessor_reciprocal_rounds_to_lower
  exact
    reciprocalProductThreshold_sourceX_rounds_to_one_of_reciprocal_scaled_product_ge
      (by norm_num [reciprocalProductThreshold_predecessorJ])
      (by norm_num [reciprocalProductThreshold_predecessorJ, reciprocalProductThreshold_candidateJ])
      hround
      reciprocalProductThreshold_predecessor_scaled_product_ge_lower_midpoint_threshold

/-- The candidate product is in the lower half-cell below `1`,
so the final round-to-even result is the predecessor of `1`. -/
theorem reciprocalProductThreshold_candidate_rounds_to_predecessor :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul reciprocalProductThreshold_candidateX
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) reciprocalProductThreshold_candidateX) =
      (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) := by
  let z : ℝ :=
    reciprocalProductThreshold_candidateX *
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) reciprocalProductThreshold_candidateX
  have hz_eq :
      z =
        (1 : ℝ) - (2251799886937606 : ℝ) * (2 : ℝ) ^ (-105 : ℤ) := by
    simpa [z] using reciprocalProductThreshold_candidate_reciprocal_product_eq
  have hzrange : ieeeDoubleFormat.finiteNormalRange z := by
    have hzpos : 0 < z := by
      rw [hz_eq]
      norm_num [zpow_neg]
    rw [finiteNormalRange, abs_of_pos hzpos]
    constructor
    · have hhalf : (1 / 2 : ℝ) ≤ z := by
        rw [hz_eq]
        norm_num [zpow_neg]
      exact le_trans reciprocalProductThreshold_ieeeDoubleFormat_minNormalMagnitude_le_half
        hhalf
    · have hle_two : z ≤ (2 : ℝ) := by
        rw [hz_eq]
        norm_num [zpow_neg]
      exact le_trans hle_two
        (le_trans (by norm_num : (2 : ℝ) ≤ 4)
          reciprocalProductThreshold_four_le_ieeeDoubleFormat_maxFiniteMagnitude)
  have hlo : (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ) ≤ z := by
    rw [hz_eq]
    norm_num [zpow_neg]
  have hhi : z < (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) := by
    rw [hz_eq]
    norm_num [zpow_neg]
  change ieeeDoubleFormat.finiteRoundToEven z =
    (1 : ℝ) - (2 : ℝ) ^ (-53 : ℤ)
  exact
    reciprocalProduct_ieeeDouble_rounds_to_predecessor_of_mem_lower_half_cell
      hzrange hlo hhi

theorem reciprocalProductThreshold_candidate_rounds_ne_one :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul reciprocalProductThreshold_candidateX
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) reciprocalProductThreshold_candidateX) ≠ (1 : ℝ) := by
  rw [reciprocalProductThreshold_candidate_rounds_to_predecessor]
  norm_num [zpow_neg]

theorem reciprocalProductThreshold_predecessor_rounds_to_one :
    ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.mul reciprocalProductThreshold_predecessorX
        (ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
          (1 : ℝ) reciprocalProductThreshold_predecessorX) =
      (1 : ℝ) := by
  let z : ℝ :=
    reciprocalProductThreshold_predecessorX *
      ieeeDoubleFormat.finiteRoundToEvenOp BasicOp.div
        (1 : ℝ) reciprocalProductThreshold_predecessorX
  have hz_eq :
      z =
        (1 : ℝ) - (2251798855991677 : ℝ) * (2 : ℝ) ^ (-105 : ℤ) := by
    simpa [z] using reciprocalProductThreshold_predecessor_reciprocal_product_eq
  have hzrange : ieeeDoubleFormat.finiteNormalRange z := by
    have hzpos : 0 < z := by
      rw [hz_eq]
      norm_num [zpow_neg]
    rw [finiteNormalRange, abs_of_pos hzpos]
    constructor
    · have hhalf : (1 / 2 : ℝ) ≤ z := by
        rw [hz_eq]
        norm_num [zpow_neg]
      exact le_trans reciprocalProductThreshold_ieeeDoubleFormat_minNormalMagnitude_le_half
        hhalf
    · have hle_two : z ≤ (2 : ℝ) := by
        rw [hz_eq]
        norm_num [zpow_neg]
      exact le_trans hle_two
        (le_trans (by norm_num : (2 : ℝ) ≤ 4)
          reciprocalProductThreshold_four_le_ieeeDoubleFormat_maxFiniteMagnitude)
  have hlo : (1 : ℝ) - (2 : ℝ) ^ (-54 : ℤ) ≤ z := by
    rw [hz_eq]
    norm_num [zpow_neg]
  have hhi : z ≤ (1 : ℝ) := by
    rw [hz_eq]
    norm_num [zpow_neg]
  change ieeeDoubleFormat.finiteRoundToEven z = (1 : ℝ)
  exact
    reciprocalProduct_ieeeDouble_rounds_to_one_of_mem_lower_middle_half_cell
      hzrange hlo hhi

end FloatingPointFormat
end NumStability

end
