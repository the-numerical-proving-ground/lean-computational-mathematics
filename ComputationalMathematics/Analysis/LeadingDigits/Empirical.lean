/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.FiniteProbability

namespace NumStability

open scoped BigOperators

noncomputable section

/-!
# Empirical leading-digit distributions

Reusable counts, frequencies, and finite probability distributions induced by
a digit classifier on a finite sample. Historical declaration names are
preserved.
-/

/-- Count of sample points classified as a given decimal leading digit. -/
def leadingDigitCount {sampleSize : ℕ}
    (digitOf : Fin sampleSize → Fin 9) (d : Fin 9) : ℕ :=
  ((Finset.univ : Finset (Fin sampleSize)).filter
    (fun i => digitOf i = d)).card

theorem leadingDigitCount_le_sampleSize {sampleSize : ℕ}
    (digitOf : Fin sampleSize → Fin 9) (d : Fin 9) :
    leadingDigitCount digitOf d ≤ sampleSize := by
  classical
  have hle :
      ((Finset.univ : Finset (Fin sampleSize)).filter
        (fun i => digitOf i = d)).card ≤
        (Finset.univ : Finset (Fin sampleSize)).card :=
    Finset.card_filter_le _ _
  simpa [leadingDigitCount] using hle

/-- Empirical frequency of a decimal leading digit in a nonempty finite sample. -/
def leadingDigitFrequency {sampleSize : ℕ} (_hsize : 0 < sampleSize)
    (digitOf : Fin sampleSize → Fin 9) (d : Fin 9) : ℝ :=
  (leadingDigitCount digitOf d : ℝ) / (sampleSize : ℝ)

theorem leadingDigitFrequency_nonneg {sampleSize : ℕ}
    (hsize : 0 < sampleSize)
    (digitOf : Fin sampleSize → Fin 9) (d : Fin 9) :
    0 ≤ leadingDigitFrequency hsize digitOf d := by
  exact div_nonneg (Nat.cast_nonneg _)
    (le_of_lt (Nat.cast_pos.mpr hsize : (0 : ℝ) < sampleSize))

theorem leadingDigitFrequency_le_one {sampleSize : ℕ}
    (hsize : 0 < sampleSize)
    (digitOf : Fin sampleSize → Fin 9) (d : Fin 9) :
    leadingDigitFrequency hsize digitOf d ≤ 1 := by
  have hden_pos : (0 : ℝ) < sampleSize := Nat.cast_pos.mpr hsize
  rw [leadingDigitFrequency, div_le_one hden_pos]
  exact_mod_cast leadingDigitCount_le_sampleSize digitOf d

theorem leadingDigitSum_digitCount_eq_sampleSize {sampleSize : ℕ}
    (digitOf : Fin sampleSize → Fin 9) :
    (∑ d : Fin 9, leadingDigitCount digitOf d) = sampleSize := by
  classical
  have hfiber :
      (Finset.univ : Finset (Fin sampleSize)).card =
        ∑ d ∈ (Finset.univ : Finset (Fin 9)),
          ((Finset.univ : Finset (Fin sampleSize)).filter
            (fun i => digitOf i = d)).card :=
    Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin sampleSize)))
      (t := (Finset.univ : Finset (Fin 9)))
      (f := digitOf)
      (by intro i hi; simp)
  simpa [leadingDigitCount] using hfiber.symm

theorem leadingDigitSum_digitFrequency_eq_one {sampleSize : ℕ}
    (hsize : 0 < sampleSize)
    (digitOf : Fin sampleSize → Fin 9) :
    (∑ d : Fin 9, leadingDigitFrequency hsize digitOf d) = 1 := by
  classical
  have hcount := leadingDigitSum_digitCount_eq_sampleSize digitOf
  have hsize_ne : (sampleSize : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hsize)
  calc
    (∑ d : Fin 9, leadingDigitFrequency hsize digitOf d)
        = (∑ d : Fin 9, (leadingDigitCount digitOf d : ℝ)) /
            (sampleSize : ℝ) := by
            simp [leadingDigitFrequency, div_eq_mul_inv, Finset.sum_mul]
    _ = (sampleSize : ℝ) / (sampleSize : ℝ) := by
            rw [← Nat.cast_sum, hcount]
    _ = 1 := by
            exact div_self hsize_ne

/-- The finite empirical digit distribution induced by any nonempty classified
sample. -/
def leadingDigitEmpiricalDigitProbability {sampleSize : ℕ}
    (hsize : 0 < sampleSize)
    (digitOf : Fin sampleSize → Fin 9) : FiniteProbability (Fin 9) where
  prob d := leadingDigitFrequency hsize digitOf d
  prob_nonneg d := leadingDigitFrequency_nonneg hsize digitOf d
  prob_sum := leadingDigitSum_digitFrequency_eq_one hsize digitOf

theorem leadingDigitEmpiricalDigitProbability_prob_eq_frequency
    {sampleSize : ℕ} (hsize : 0 < sampleSize)
    (digitOf : Fin sampleSize → Fin 9) (d : Fin 9) :
    (leadingDigitEmpiricalDigitProbability hsize digitOf).prob d =
      leadingDigitFrequency hsize digitOf d :=
  rfl

theorem leadingDigitEmpiricalDigitProbability_prob_le_one
    {sampleSize : ℕ} (hsize : 0 < sampleSize)
    (digitOf : Fin sampleSize → Fin 9) (d : Fin 9) :
    (leadingDigitEmpiricalDigitProbability hsize digitOf).prob d ≤ 1 := by
  simpa [leadingDigitEmpiricalDigitProbability_prob_eq_frequency]
    using leadingDigitFrequency_le_one hsize digitOf d

end

end NumStability
